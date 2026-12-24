import Cost.Proof.Switch
import MoulinHelped.Counted.Proof.Programs.AlgTab
import MoulinHelped.Counted.Proof.Programs.Port
import MoulinHelped.Counted.Proof.Programs.TopNone
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 600
namespace MoulinHelped.Counted.Programs.Part
open Classical Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {α : Type} {E : Library} {v w : Val} {k : ℕ}

def byTag (ws : List Val) : Code := Cost.pick .fst (ws.map quote) 0
theorem ev_tag {ws : List Val} {e : α} {r : Cost.Rep α} (h : v.fst = num k) (hk : k < 32) (hw : ws[k]? = some w) (hr : r e w)
    (hn : w.size ≤ 2 ^ 18) : Ev E v e r (byTag ws) (2 ^ 20) := by
  have a : k.size ≤ 5 := Nat.size_le.2 hk
  have b := Nat.mul_le_mul (show k + 1 ≤ 32 by omega) (show 1 + 3 * k.size + 6 ≤ 22 by omega)
  exact (Ev.pick (tag := .fst) (k := k) (m := 1) (c := quote w) (n := w.size) (by rw [← h]; rfl) (by rw [List.getElem?_map, hw]; rfl)
    ⟨w, _, run_quote E v w, hr, le_rfl⟩).le (by omega)
theorem size_tags : ∀ (ws : List Val) (i : ℕ), i + ws.length ≤ 32 →
    (Cost.pick .fst (ws.map quote) i).size ≤ (ws.map Val.size).sum + 12 * ws.length + 1
  | [], _, _ => by simp [Cost.pick, Code.size]
  | u :: ws, i, h => by
    have := size_tags ws (i + 1) (by simp only [List.length_cons] at h; omega)
    have a : i.size ≤ 5 := Nat.size_le.2 (by simp only [List.length_cons] at h; omega)
    simp only [List.map_cons, Cost.pick, Code.size, size_quote, List.sum_cons, List.length_cons]; omega

theorem zeros_made : ∃ t : Val, t.size ≤ 78337 ∧ ∀ i < 1536, t.get (num i).path = code (0 : ℤ) := by
  have key (n : ℕ) (e : n = 1536) : ∃ t : Val, t.size ≤ n * (4 * 12 + 3) + 1 ∧ ∀ i < n, t.get (num i).path = code (0 : ℤ) :=
    ⟨laid n fun _ => code (0 : ℤ), size_laid' (N := n) (by rw [wd_eq, e]; decide +kernel) le_rfl fun _ _ => by decide,
      fun i h => by rw [get_laid, if_pos h]⟩
  exact key _ rfl
def zeros : Val := zeros_made.choose
theorem size_zeros : zeros.size ≤ 78337 := zeros_made.choose_spec.1
theorem zeros_table {n : ℕ} (h : n ≤ 1536) : table (sized 70) (0 : Fin n → ℤ) zeros := fun i => by
  change sized 70 (0 : ℤ) (zeros.get (num i.val).path)
  rw [zeros, zeros_made.choose_spec.2 _ (i.isLt.trans_le h)]; exact ⟨rfl, by decide⟩
theorem zeros_pairs : pairs 70 0 (pair zeros zeros) :=
  ⟨⟨zeros_table (by norm_num), zeros_table (by norm_num)⟩, by have := size_zeros; change zeros.size + zeros.size + 1 ≤ _; omega⟩
def blank : Val := num (2 ^ 512)
theorem blank_code : blank = code (List.replicate 64 0 : Bytes) :=
  congrArg num (by decide +kernel : 2 ^ 512 = Nat.ofDigits 256 ((List.replicate 64 (0 : Fin 256)).map Fin.val ++ [1]))
theorem size_blank : blank.size = 514 := by decide +kernel
theorem blank_sized : sized 520 (List.replicate 64 0 : Bytes) blank ∧ (List.replicate 64 0 : Bytes).length = 64 :=
  ⟨⟨blank_code, by rw [size_blank]; norm_num⟩, rfl⟩
theorem empty_sized {b : ℕ} (h : 2 ≤ b) : sized b ([] : Bytes) (num 1) := ⟨rfl, h⟩
abbrev hush : Val := pair (num 0) (num 0)
def repliesOf (a b : Val) : List Val := [num 0, hush, hush, hush, num 0, tuple [num 0, num 0, num 0, num 0, num 0], hush, hush, hush, hush,
  a, num 0, num 0, a, num 0, num 0, num 0, num 1, num 0, num 1, num 0, num 1, num 0, num 0, b, num 0, num 1, num 1, hush, hush, num 0]
theorem size_repliesOf (a b : Val) : (byTag (repliesOf a b)).size ≤ 2 * a.size + b.size + 450 := by
  refine (size_tags (repliesOf a b) 0 (by simp [repliesOf])).trans ?_
  simp only [repliesOf, tuple, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
    List.foldr, Val.size, Nat.size_zero, Nat.size_one]
  omega
abbrev replies : List Val := repliesOf blank (pair zeros zeros)
theorem size_replies : (byTag replies).size ≤ 2 ^ 18 := by
  have := size_zeros
  have e : (pair zeros zeros).size = zeros.size + zeros.size + 1 := rfl
  have a := size_repliesOf blank (pair zeros zeros)
  rw [size_blank, e] at a
  have key (s z : ℕ) (h : s ≤ 2 * 514 + (z + z + 1) + 450) (h' : z ≤ 78337) : s ≤ 2 ^ 18 := by omega
  exact key _ _ a this
theorem count_zero : cnt (0 : ℕ) (num 0) := ⟨rfl, by decide⟩
theorem drawn_zero : drawn 0 (num 0) := ⟨fun _ => by rw [get_zero]; exact ⟨rfl, by decide⟩, by decide⟩
theorem vals_zero : vals 0 (num 0) :=
  ⟨⟨fun _ => by rw [get_zero]; exact ⟨⟨rfl, by decide⟩, rfl, by decide⟩, by decide⟩, fun _ _ => rfl⟩

theorem sec_reply {β : ℕ} {x : SecretCall G} (hx : ¬ Linking.Sec.isOra x) (h : secCall β x v) :
    Ev E v (noSec x) (secReply x) (byTag replies) (2 ^ 20) := by
  have big : (pair zeros zeros).size ≤ 2 ^ 18 := by have := size_zeros; change zeros.size + zeros.size + 1 ≤ _; omega
  have b64 : blank.size ≤ 2 ^ 18 := by rw [size_blank]; norm_num
  cases x
  case ask => exact absurd rfl hx
  case hash => exact ev_tag h.1 (by decide) rfl blank_sized b64
  case hedge => exact ev_tag h.1 (by decide) rfl trivial (by decide)
  case source => exact ev_tag (k := 12) (by rw [show v = _ from h]; rfl) (by decide) rfl trivial (by decide)
  case nonce => exact ev_tag (k := 13) (by rw [show v = _ from h]; rfl) (by decide) rfl blank_sized b64
  case seed => exact ev_tag (k := 14) (by rw [show v = _ from h]; rfl) (by decide) rfl count_zero (by decide)
  case enc => exact ev_tag h.1 (by decide) rfl rfl (by decide)
  case pair => obtain ⟨_, _, _, _, rfl, -⟩ := h; exact ev_tag rfl (by decide) rfl count_zero (by decide)
  case outside => obtain ⟨_, _, rfl, -⟩ := h; exact ev_tag rfl (by decide) rfl (empty_sized (by norm_num)) (by decide)
  case run => obtain ⟨_, _, rfl, -⟩ := h; exact ev_tag rfl (by decide) rfl count_zero (by decide)
  case tag => obtain ⟨_, _, rfl, -⟩ := h; exact ev_tag rfl (by decide) rfl (empty_sized (by norm_num)) (by decide)
  case check => obtain ⟨_, _, _, rfl, -⟩ := h; exact ev_tag rfl (by decide) rfl ⟨rfl, by decide⟩ (by decide)
  case commitHash => obtain ⟨_, _, rfl, -⟩ := h; exact ev_tag rfl (by decide) rfl (empty_sized (by norm_num)) (by decide)
  case onlinePad => obtain ⟨_, _, rfl, -⟩ := h; exact ev_tag rfl (by decide) rfl drawn_zero (by decide)
  case draws => obtain ⟨_, rfl, -⟩ := h; exact ev_tag rfl (by decide) rfl drawn_zero (by decide)
  case dither => obtain ⟨_, _, _, rfl, -⟩ := h; exact ev_tag rfl (by decide) rfl zeros_pairs big
  case wideMask => exact ev_tag (k := 25) (by rw [show v = _ from h]; rfl) (by decide) rfl vals_zero (by decide)
  case disclose => obtain ⟨_, _, rfl, -⟩ := h; exact ev_tag rfl (by decide) rfl (empty_sized (by norm_num)) (by decide)
  case refused => obtain ⟨_, _, rfl, -⟩ := h; exact ev_tag rfl (by decide) rfl (empty_sized (by norm_num)) (by decide)
theorem move_reply {β : ℕ} {x : Move G} (hx : ¬ x.isOra) (h : moveCall β x v) :
    Ev E v (noMove x) (moveReply x) (byTag replies) (2 ^ 20) := by
  rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _)
  all_goals first
    | exact absurd rfl hx
    | (obtain ⟨_, _, rfl, -⟩ := h; exact ev_tag (k := 30) rfl (by decide) rfl ⟨by decide, rfl⟩ (by decide))
    | (obtain ⟨_, rfl, -⟩ := h; exact ev_tag rfl (by decide) rfl ⟨rfl, fun _ e => nomatch e⟩ (by decide))
    | (obtain ⟨_, _, _, rfl, -⟩ := h; exact ev_tag rfl (by decide) rfl rfl (by decide))
    | (obtain ⟨_, _, _, rfl, -⟩ := h; exact ev_tag rfl (by decide) rfl ⟨rfl, fun _ e => nomatch e⟩ (by decide))
    | (obtain ⟨_, _, _, _, rfl, -⟩ := h; exact ev_tag rfl (by decide) rfl ⟨rfl, fun _ e => nomatch e⟩ (by decide))
    | exact ev_tag h.1 (by decide) rfl rfl (by decide)
    | exact ev_tag (k := 4) (by rw [show v = _ from h]; rfl) (by decide) rfl count_zero (by decide)
    | exact ev_tag (k := 5) (by rw [show v = _ from h]; rfl) (by decide) rfl
        ⟨_, _, _, _, _, rfl, count_zero, fun _ _ e => by simp [noMove] at e, count_zero, rfl, fun _ _ e => by simp [noMove] at e⟩ (by decide)
theorem bare_reply {β : ℕ} {ideal : Bool} {x : StepCall G} (hx : ¬ Beneath.isOra (G := G) (.inl x)) (h : bareCall β ideal x v) :
    Ev E v (noBeneath (.inl x)) (bareReply ideal x) (byTag replies) (2 ^ 20) := by
  rcases x with y | _ | _ | _ | _
  · by_cases e : ∃ c, y = .abort c
    · obtain ⟨c, rfl⟩ := e
      refine ev_tag h.1.1 (by decide) rfl ?_ (by decide)
      cases ideal
      · exact ⟨by decide, fun e => by simp [Val.fst] at e, fun e => nomatch e⟩
      · rfl
    · have := move_reply (E := E) hx h.1
      rcases y with _ | _ | _ | _ | _ <;> first | exact this | exact absurd ⟨_, rfl⟩ e
  · obtain ⟨_, _, _, _, _, rfl, -⟩ := h; exact ev_tag rfl (by decide) rfl rfl (by decide)
  · obtain ⟨_, _, _, rfl, -⟩ := h; exact ev_tag rfl (by decide) rfl rfl (by decide)
  · obtain ⟨_, _, _, _, rfl, -⟩ := h; exact ev_tag rfl (by decide) rfl ⟨rfl, fun _ e => nomatch e⟩ (by decide)
  · obtain ⟨_, _, _, rfl, -⟩ := h; exact ev_tag rfl (by decide) rfl rfl (by decide)
theorem same_tag {e : α} {r : Cost.Rep α} {ws : List Val} {n : ℕ} (h : w.fst = v.fst) (H : Ev E v e r (byTag ws) n) :
    Ev E w e r (byTag ws) n := by
  have key : ∀ (ws : List Val) (i : ℕ), run E (Cost.pick .fst (ws.map quote) i) w = run E (Cost.pick .fst (ws.map quote) i) v := fun ws => by
    induction ws with
    | nil => exact fun _ => rfl
    | cons u ws ih => intro i; simp only [List.map_cons, Cost.pick, run, h, ih, run_quote]
  obtain ⟨u, m, h1, h2⟩ := H.out
  exact ⟨u, m, (key ws 0).trans h1, h2⟩
theorem beneath_reply {β : ℕ} {ideal : Bool} {x : StepCall G ⊕ SecretCall G} {φ} (hx : ¬ Beneath.isOra x) (h : beneathCall β ideal x v) :
    Ev E v (noBeneath x) ((beneathPort β φ ideal).reply x) (byTag replies) (2 ^ 20) := by
  rcases x with x | x <;> obtain ⟨u, hu, rfl⟩ := h
  exacts [same_tag (v := u) rfl (bare_reply hx hu), same_tag (v := u) rfl (sec_reply hx hu)]
theorem ring_reply {φ} {x : KemCall G} (h : (ringPort φ).call x (.inl v)) :
    Ev E v (noRing x) ((ringPort φ).reply x) (byTag [num 0, num 0, pair (num 1) (num 0)]) (2 ^ 20) := by
  obtain ⟨_, ⟨⟩, h, -⟩ := h
  cases x
  · exact ev_tag (k := 1) (by rw [show v = _ from h]; rfl) (by decide) rfl rfl (by decide)
  · obtain ⟨_, rfl, -⟩ := h
    exact ev_tag rfl (by decide) rfl ⟨empty_sized (by norm_num), rfl, by decide⟩ (by decide)
theorem ev_zero {e : α} {r : Cost.Rep α} (h : r e (num 0)) : Ev E v e r (.num 0) (2 ^ 20) := ⟨_, 1, rfl, h, by norm_num⟩
end MoulinHelped.Counted.Programs.Part
