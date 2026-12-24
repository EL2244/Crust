import MoulinHelped.Counted.Proof.Programs.ByteFieldPlan
import MoulinHelped.Counted.Proof.Programs.ByteWord
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Programs.Byte
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n x y N N' β π : ℕ} {t : Task G}
variable {s r : List (Party G)} {f g : Form} {j j' : ℕ} {c₁ c₂ c₃ c₄ c₅ c₆ c₇ : Code} {m₁ m₂ m₃ m₄ m₅ m₆ m₇ : ℕ}

theorem many_seatList (h : many seat a s w) (e : a ≤ 256) : seatList s w :=
  many_mono (fun _ _ => sized_le (by decide)) h (h.1.trans e)
theorem seatList_many [Fair G] (h : seatList s w) : many seat 256 s w := many_mono (fun j _ u => ⟨u.1, u.1 ▸ seat_size j⟩) h h.1
class Lists (E : Library) (v : Val) (s : List (Party G)) (c : outParam Code) (m : outParam ℕ) : Prop where ev : Ev E v s seatList c m
instance [h : Ev E v s (many seat a) c m] [e : Le a 256] : Lists E v s c m := ⟨h.as fun _ u => many_seatList u e.out⟩
theorem no_name : Ev E v "" named (.num 1) 2 := ⟨_, _, rfl, ⟨rfl, by decide⟩, by decide⟩
theorem no_form : Ev E v ([] : Form) (counted 0 0) (.num 0) 1 := Writes.ev
theorem no_count : Ev E v 0 (upto long) (.num 0) 1 := ⟨_, _, rfl, ⟨rfl, Nat.zero_le _⟩, le_rfl⟩
theorem no_side : Ev E v false (sized 2) (.num 0) 1 := inferInstance
abbrev fieldCode (tag : ℕ) (c₁ c₂ c₃ c₄ c₅ c₆ c₇ : Code) : Code :=
  .pair (.num tag) (.pair c₁ (.pair c₂ (.pair c₃ (.pair c₄ (.pair c₅ (.pair c₆ c₇))))))
theorem ev_field {x : Field G} (tag : ℕ) {y : String} {d : Bool} (e : fieldParts x = (tag, s, r, f, g, y, n, d)) (ht : tag ≤ 12)
    (h₁ : Ev E v s seatList c₁ m₁) (h₂ : Ev E v r seatList c₂ m₂) (h₃ : Ev E v f (counted N j) c₃ m₃) (h₄ : Ev E v g (counted N' j') c₄ m₄)
    (h₅ : Ev E v y named c₅ m₅) (h₆ : Ev E v n (upto long) c₆ m₆) (h₇ : Ev E v d (sized 2) c₇ m₇) (l : N + N' ≤ long) (l' : j + j' ≤ 6)
    (hw : ∀ n, x = .word n → n ≤ 64) : Ev E v x field (fieldCode tag c₁ c₂ c₃ c₄ c₅ c₆ c₇) (m₁ + m₂ + m₃ + m₄ + m₅ + m₆ + m₇ + 12) := by
  have h₀ : Ev E v tag (upto 12) (.num tag) 5 := ⟨_, _, rfl, ⟨rfl, ht⟩, Nat.succ_le_succ (Nat.size_le.2 (by omega))⟩
  obtain ⟨_, _, -, p, -⟩ := h₃.out; obtain ⟨_, _, -, q, -⟩ := h₄.out
  have h₃ := h₃.as (r' := form) fun _ u => counted_form u (by omega) (by omega)
  have h₄ := h₄.as (r' := form) fun _ u => counted_form u (by omega) (by omega)
  refine ((inferInstance : Ev E v (tag, s, r, f, g, y, n, d) fieldRep _ _).as fun _ u => ⟨e ▸ u, ?_, hw⟩).le (by omega)
  have := p.1.1; have := q.1.1; have := p.2; have := q.2
  rw [e]; dsimp only; exact ⟨by rw [List.length_append]; omega, by rw [List.map_append, List.sum_append]; omega⟩
theorem ev_long (h : Up E v n N c m) (e : N ≤ long) : Ev E v n (upto long) c m := h.ev.as fun _ u => ⟨u.1, u.2.trans e⟩
instance : Ev E v (.nonces : Field G) field (fieldCode 0 (.num 0) (.num 0) (.num 0) (.num 0) (.num 1) (.num 0) (.num 0)) 20 :=
  ev_field 0 (by rfl) (by decide) evNil evNil no_form no_form no_name no_count no_side (by decide) (by decide) (by intro _ u; cases u)
instance [h : Lists E v s c m] [h' : Lists E v r c' m'] :
    Ev E v (.ciphertexts s r : Field G) field (fieldCode 1 c c' (.num 0) (.num 0) (.num 1) (.num 0) (.num 0)) (m + m' + 18) :=
  (ev_field 1 (by rfl) (by decide) h.ev h'.ev no_form no_form no_name no_count no_side (by decide) (by decide) (by intro _ u; cases u)).le (by omega)
instance {d : Bool} [h : Ev E v d (sized 2) c m] :
    Ev E v (.deal d : Field G) field (fieldCode 2 (.num 0) (.num 0) (.num 0) (.num 0) (.num 1) (.num 0) c) (m + 19) :=
  (ev_field 2 (by rfl) (by decide) evNil evNil no_form no_form no_name no_count h (by decide) (by decide) (by intro _ u; cases u)).le (by omega)
instance [h : Lists E v s c m] [h' : Writes E v f N j c' m'] [e : Le N long] [e' : Le j 6] :
    Ev E v (.sum s f : Field G) field (fieldCode 3 c (.num 0) c' (.num 0) (.num 1) (.num 0) (.num 0)) (m + m' + 18) :=
  (ev_field 3 (by rfl) (by decide) h.ev evNil h'.ev no_form no_name no_count no_side e.out e'.out (by intro _ u; cases u)).le (by omega)
instance [h' : Writes E v f N j c' m'] [e : Le N long] [e' : Le j 6] :
    Ev E v (.list f : Field G) field (fieldCode 4 (.num 0) (.num 0) c' (.num 0) (.num 1) (.num 0) (.num 0)) (m' + 19) :=
  (ev_field 4 (by rfl) (by decide) evNil evNil h'.ev no_form no_name no_count no_side e.out e'.out (by intro _ u; cases u)).le (by omega)
instance {y : String} [h : Lists E v s c₁ m₁] [h' : Lists E v r c₂ m₂] [h₃ : Writes E v f N j c₃ m₃] [h₄ : Writes E v g N' j' c₄ m₄]
    [h₅ : Ev E v y named c₅ m₅] [e : Le (N + N') long] [e' : Le (j + j') 6] :
    Ev E v (.echo y s r f g : Field G) field (fieldCode 5 c₁ c₂ c₃ c₄ c₅ (.num 0) (.num 0)) (m₁ + m₂ + m₃ + m₄ + m₅ + 14) :=
  (ev_field 5 (by rfl) (by decide) h.ev h'.ev h₃.ev h₄.ev h₅ no_count no_side e.out e'.out (by intro _ u; cases u)).le (by omega)
instance {y : String} {d : Bool} [h : Writes E v [(d, n)] N j c m] [h' : Ev E v y named c' m'] [e : Le N long] [e' : Le j 6] :
    Ev E v (.batched y (d, n) : Field G) field (fieldCode 6 (.num 0) (.num 0) c (.num 0) c' (.num 0) (.num 0)) (m + m' + 17) :=
  (ev_field 6 (by rfl) (by decide) evNil evNil h.ev no_form h' no_count no_side e.out e'.out (by intro _ u; cases u)).le (by omega)
instance [h : Lists E v s c m] [h' : Writes E v f N j c' m'] [e : Le N long] [e' : Le j 6] :
    Ev E v (.toCoordinator s f : Field G) field (fieldCode 7 c (.num 0) c' (.num 0) (.num 1) (.num 0) (.num 0)) (m + m' + 18) :=
  (ev_field 7 (by rfl) (by decide) h.ev evNil h'.ev no_form no_name no_count no_side e.out e'.out (by intro _ u; cases u)).le (by omega)
instance [h : Lists E v s c m] :
    Ev E v (.octets s : Field G) field (fieldCode 8 c (.num 0) (.num 0) (.num 0) (.num 1) (.num 0) (.num 0)) (m + 19) :=
  (ev_field 8 (by rfl) (by decide) h.ev evNil no_form no_form no_name no_count no_side (by decide) (by decide) (by intro _ u; cases u)).le (by omega)
instance [h : Up E v n N c m] [e : Le N 64] :
    Ev E v (.word n : Field G) field (fieldCode 9 (.num 0) (.num 0) (.num 0) (.num 0) (.num 1) c (.num 0)) (m + 19) :=
  (ev_field 9 (by rfl) (by decide) evNil evNil no_form no_form no_name (ev_long h (e.out.trans (by decide))) no_side (by decide) (by decide)
    fun _ u => by cases u; exact h.ev.most.trans e.out).le (by omega)
instance [h : Up E v n N c m] [e : Le N long] :
    Ev E v (.image n : Field G) field (fieldCode 10 (.num 0) (.num 0) (.num 0) (.num 0) (.num 1) c (.num 0)) (m + 19) :=
  (ev_field 10 (by rfl) (by decide) evNil evNil no_form no_form no_name (ev_long h e.out) no_side (by decide) (by decide) (by intro _ u; cases u)).le (by omega)
instance [h : Up E v n N c m] [e : Le N long] :
    Ev E v (.packed n : Field G) field (fieldCode 11 (.num 0) (.num 0) (.num 0) (.num 0) (.num 1) c (.num 0)) (m + 19) :=
  (ev_field 11 (by rfl) (by decide) evNil evNil no_form no_form no_name (ev_long h e.out) no_side (by decide) (by decide) (by intro _ u; cases u)).le (by omega)
instance [h : Up E v n N c m] [e : Le N long] :
    Ev E v (.clear n : Field G) field (fieldCode 12 (.num 0) (.num 0) (.num 0) (.num 0) (.num 1) c (.num 0)) (m + 19) :=
  (ev_field 12 (by rfl) (by decide) evNil evNil no_form no_form no_name (ev_long h e.out) no_side (by decide) (by decide) (by intro _ u; cases u)).le (by omega)

def wavingOn (S : List (Party G)) (f n live taken : ℕ) : List (List (Field G)) :=
  [[.echo "sign" S S], [.batched "w" (true, 1536 * n)], [.echo "w listed" S S [(true, MoulinMajority.Check.ceilDiv (1536 * n) (f + 1))]],
   [.echo "gv" S S [(false, live)]], [.echo "acc" S S [(false, live)]], [.toCoordinator S [(true, 1280 * taken)]]]
theorem flights_le {l : List (List (Field G))} (h : Ev E v l (many (many field a) b) c m) (e : a ≤ 4) (e' : b ≤ n) :
    Ev E v l (many fields n) c m := h.as fun _ u => many_mono (fun _ _ p => p.le (p.1.trans e)) u (u.1.trans e')
theorem waving_made (G : Setup) : Grants G (2 ^ 13) (_root_.Cost.both task (_root_.Cost.both (upto 32) (_root_.Cost.both (upto 32) (upto 32))))
    (fun x : Task G × ℕ × ℕ × ℕ => onlineRounds x.1 x.2.1 x.2.2.1 x.2.2.2) (many fields 6) (2 ^ 14) 2 :=
  ⟨_, fun k E β π _ z => by
    have A : Ev E z.w (z.a.1.partyList, z.a.1.f, z.a.2) (_root_.Cost.both (many seat 128) (_root_.Cost.both (upto 63) (_root_.Cost.both (upto 32) (_root_.Cost.both (upto 32) (upto 32))))) _ _ := inferInstance
    exact (A.once (f := fun y => wavingOn y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2) fun y =>
      Ev.le (n := 2 ^ 13) (flights_le (by unfold wavingOn; infer_instance) (by decide) (by decide)) (by decide +kernel)).le (by omega),
    Sized.out.trans (by decide +kernel)⟩
def brieflyOn (T : List (Party G)) (g n live : ℕ) : List (List (Field G)) :=
  [[.sum T [(true, 1536 * n)]], [.sum T [(false, live), (true, 8 * live)]],
   [.sum T [(false, 4 * live), (true, 8 * g * live)]], [.sum T [(false, 1280 * live)]]]
theorem card_keep [Fair G] (h : t.Ok) : #t.signers ≤ 128 := (card_le_card (signers_sub t)).trans (card_old h)
theorem ev_keep [Lends E G k β π] (h : Ev E v t task c m) : Ev E v (t.signers.sort (· ≤ ·)) (many seat 128) (.comp (signers_made G).code c)
    (m + (2 ^ 22 + 130 * π) + 1) := ((signers_made G).ev h).as fun _ g => seatSet_sort g (card_keep h.ok)
theorem briefly_made (G : Setup) : Grants G (2 ^ 13) (_root_.Cost.both task (_root_.Cost.both (upto 32) (upto 32)))
    (fun x : Task G × ℕ × ℕ => fastRounds x.1 x.2.1 x.2.2) (many fields 6) (2 ^ 23) 130 :=
  ⟨_, fun k E β π _ z => by
    have := ev_keep (inferInstance : Ev E z.w z.a.1 task _ _)
    have A : Ev E z.w (z.a.1.signers.sort (· ≤ ·), z.a.2) (_root_.Cost.both (many seat 128) (_root_.Cost.both (upto 32) (upto 32))) _ _ := inferInstance
    have e : fastRounds z.a.1 z.a.2.1 z.a.2.2 =
        brieflyOn (z.a.1.signers.sort (· ≤ ·)) (z.a.1.signers.sort (· ≤ ·)).length z.a.2.1 z.a.2.2 := by rw [length_sort]; rfl
    beta_reduce; rw [e]
    exact (A.once (f := fun y => brieflyOn y.1 y.1.length y.2.1 y.2.2) fun y =>
      Ev.le (n := 2 ^ 13) (flights_le (by unfold brieflyOn; infer_instance) (by decide) (by decide)) (by decide +kernel)).le (by omega),
    Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Counted.Programs.Byte
