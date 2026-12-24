import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.Port
import MoulinMajority.Counted.Proof.Programs.LawResend
import MoulinMajority.Counted.Proof.Programs.TopStub
/-! # The replies past the cap on moves, and moves that are passed on -/
open Cost MoulinMajority.IdealSigner
noncomputable section
set_option exponentiation.threshold 600
set_option maxRecDepth 4000
namespace MoulinMajority.Adaptive.OnBytes.Code
attribute [local instance] Bad.none
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open MoulinMajority.Counted.Programs (noOra noFun Refuses Resends range_size size_tuple)
open MoulinMajority.Counted.Programs.Part (byTag size_tags hush blank zeros repliesOf blank_sized size_blank blank_code size_zeros zeros_pairs empty_sized count_zero
  drawn_zero vals_zero same_tag ev_zero)
open MoulinMajority.Counted.Programs.Resend (resends_id tag_size tagged fn_size size1 size3 size4 ora_size)
open MoulinMajority.Adaptive.Code (seat_size set_size)
variable {G : Setup} {α : Type} {E : Library} {v w : Val} {β b n : ℕ} {φ : Fees} {ideal : Bool}

def noCall : (x : Counted.Call G) → x.Reply
  | .h _ => 0 | .a _ => 0 | .hash _ => 0 | .g .. => 0 | .prf .. => 0 | .fall _ => num 0
  | .committee .. | .outside .. | .start .. | .reply .. | .abort _ | .sign .. | .hedge .. | .refused .. => none
def noMove : (x : Move G) → x.Reply
  | .start .. => .quiet | .reply .. => .quiet | .abort _ => .quiet | .look => ([], 0) | .online (.ora z) => noOra z
  | .online .look => ([], [], []) | .online (.next ..) => .quiet | .online (.sign ..) => .quiet
def noAct : (x : Act G) → x.Reply | .move y => noMove y | .fall _ => none
def noSec : (x : SecretCall G) → x.Reply
  | .ask f => noFun f | .hash _ => List.replicate 64 0 | .nonce => List.replicate 64 0 | .outside .. => [] | .tag .. => []
  | .commitHash .. => [] | .disclose .. => [] | .hedge .. => () | .source _ => () | .seed => 0 | .pair .. => 0 | .run .. => 0
  | .enc _ => none | .check .. => false | .onlinePad .. => 0 | .draws .. => 0 | .dither .. => 0 | .wide _ => 0 | .refused .. => []
  | .fall .. => ⟨0, [], [], []⟩
def noStep : (x : StepCall G) → x.Reply | .move y => noMove y | .reply .. => .quiet | .next .. => .quiet | .fall _ => {}
def noBeneath : (x : StepCall G ⊕ SecretCall G) → Beneath G x | .inl y => noStep y | .inr y => noSec y

theorem no_call {f} (x : Counted.Call G) (h : ¬ x.isOra) : (topPort β b f).reply x (noCall x) (num 0) := by
  cases x <;> first | exact absurd rfl h | exact ⟨rfl, by decide⟩ | exact ⟨rfl, Nat.le_add_left_of_le (by decide)⟩
theorem ev_tag {ws : List Val} {e : α} {r : Rep α} (h : v.fst = num n) (hw : ws[n]? = some w) (hr : r e w)
    (hn : w.size ≤ 2 ^ 18 := by decide) (hk : n < 32 := by decide) : Ev E v e r (byTag ws) (2 ^ 19) := by
  have a : n.size ≤ 5 := Nat.size_le.2 hk
  have b := Nat.mul_le_mul (show n + 1 ≤ 32 by omega) (show 1 + 3 * n.size + 6 ≤ 22 by omega)
  exact (Ev.pick (tag := .fst) (k := n) (m := 1) (c := quote w) (n := w.size) (by rw [← h]; rfl) (by rw [List.getElem?_map, hw]; rfl)
    ⟨w, _, run_quote E v w, hr, le_rfl⟩).le (by omega)
/-- The replies to moves by their tags, and the reply to a fall. -/
abbrev moveReplies (x : Val) : List Val := (repliesOf (num 0) (num 0)).take 10 ++ [x]
abbrev secReplies : List Val := repliesOf blank (pair zeros zeros) ++ [pair blank (pair (num 0) hush)]
abbrev heldZero : Val := tuple [num 0, num 0, num 0, hush]
theorem move_reply {x : Move G} {u} (hx : ¬ x.isOra) (h : moveCall β x v) : Ev E v (noMove x) (moveReply x) (byTag (moveReplies u)) (2 ^ 19) := by
  rcases x with _ | _ | _ | _ | (_ | _ | _ | _)
  all_goals first
    | exact absurd rfl hx
    | (obtain ⟨_, rfl, -⟩ := h; exact ev_tag rfl rfl ⟨rfl, fun _ e => nomatch e⟩)
    | (obtain ⟨_, _, _, rfl, -⟩ := h; exact ev_tag rfl rfl rfl)
    | (obtain ⟨_, _, _, rfl, -⟩ := h; exact ev_tag rfl rfl ⟨rfl, fun _ e => nomatch e⟩)
    | exact ev_tag h.1 rfl rfl
    | exact ev_tag (n := 4) (by rw [show v = _ from h]; rfl) rfl count_zero
    | exact ev_tag (n := 5) (by rw [show v = _ from h]; rfl) rfl
        ⟨_, _, _, _, _, rfl, count_zero, fun _ _ e => by simp [noMove] at e, count_zero, rfl, fun _ _ e => by simp [noMove] at e⟩
theorem no_act : Refuses E (actPort (G := G) β φ b) Act.isOra noAct (byTag (moveReplies (num 0))) := by
  rintro (x | j) _ hx ⟨_, ⟨⟩, h, -⟩
  · refine ((move_reply hx h).le (by norm_num)).as fun _ g => ⟨g, ?_⟩
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> first | trivial | exact Nat.zero_le _
  · obtain rfl : _ = code (10, j) := h
    exact Ev.le (ev_tag (n := 10) (w := num 0) rfl rfl rfl) (by norm_num)
theorem step_reply {x : StepCall G} (hb : 3 ≤ b) (hx : ¬ Beneath.isOra (G := G) (.inl x)) (h : bareCall β ideal x v) :
    Ev E v (noStep x) (bareReply b ideal x) (byTag (moveReplies heldZero)) (2 ^ 19) := by
  rcases x with y | _ | _ | j
  · have := move_reply (E := E) (u := heldZero) hx h.1
    rcases y with _ | _ | _ | _ | _
    case abort => exact ev_tag h.1.1 rfl (by cases ideal; exacts [⟨by decide, fun e => by simp [Val.fst] at e, fun e => nomatch e⟩, rfl])
    all_goals exact this
  · obtain ⟨_, _, _, _, _, rfl, -⟩ := h; exact ev_tag rfl rfl rfl
  · obtain ⟨_, _, _, rfl, -⟩ := h; exact ev_tag rfl rfl rfl
  · have z {γ : Type} [Zero γ] {r : Rep γ} : byRank r j 0 (num 0) (num 0) :=
      ⟨fun _ => none, fun _ => none, fun _ => get_zero _, fun _ => get_zero _, fun _ => rfl⟩
    exact ev_tag (n := 10) (by rw [show _ = code (10, j) from h]; rfl) rfl ⟨⟨rfl, hb⟩, fun _ => ⟨fun _ _ => get_zero _, z, z⟩⟩
theorem sec_reply {x : SecretCall G} (hb : 2 ^ 10 ≤ b) (hx : ¬ Linking.Sec.isOra x) (h : secCall β x v) :
    Ev E v (noSec x) (secReply b x) (byTag secReplies) (2 ^ 19) := by
  have big : (pair zeros zeros).size ≤ 2 ^ 18 := by have := size_zeros; change zeros.size + zeros.size + 1 ≤ _; omega
  have b64 : blank.size ≤ 2 ^ 18 := by rw [size_blank]; norm_num
  have e {n} (h : 2 ≤ n := by norm_num) := empty_sized h
  cases x
  case ask => exact absurd rfl hx
  case hash => exact ev_tag h.1 rfl blank_sized b64
  case hedge => exact ev_tag h.1 rfl trivial
  case enc => exact ev_tag h.1 rfl rfl
  case source => exact ev_tag (n := 12) (by rw [show v = _ from h]; rfl) rfl trivial
  case nonce => exact ev_tag (n := 13) (by rw [show v = _ from h]; rfl) rfl blank_sized b64
  case seed => exact ev_tag (n := 14) (by rw [show v = _ from h]; rfl) rfl count_zero
  case pair => obtain ⟨_, _, _, _, rfl, -⟩ := h; exact ev_tag rfl rfl count_zero
  case run => obtain ⟨_, _, rfl, -⟩ := h; exact ev_tag rfl rfl count_zero
  case outside | tag | commitHash | disclose | refused => obtain ⟨_, _, rfl, -⟩ := h; exact ev_tag rfl rfl e
  case check => obtain ⟨_, _, _, rfl, -⟩ := h; exact ev_tag rfl rfl ⟨rfl, by decide⟩
  case onlinePad => obtain ⟨_, _, rfl, -⟩ := h; exact ev_tag rfl rfl drawn_zero
  case draws => obtain ⟨_, rfl, -⟩ := h; exact ev_tag rfl rfl drawn_zero
  case dither => obtain ⟨_, _, _, rfl, -⟩ := h; exact ev_tag rfl rfl zeros_pairs big
  case wide => exact ev_tag h.1 rfl vals_zero
  case fall =>
    obtain ⟨_, _, rfl, -⟩ := h
    have s : (pair blank (pair (num 0) hush)).size = 520 := by rw [Val.size, size_blank]; rfl
    exact ev_tag rfl rfl ⟨by rw [blank_code]; rfl, by omega⟩ (by omega)
theorem no_sec (hb : 2 ^ 10 ≤ b) : Refuses E (secPort (G := G) β φ b) Linking.Sec.isOra noSec (byTag secReplies) :=
  fun _ _ hx ⟨_, e, h, _⟩ => (sec_reply hb hx (Sum.inl.inj e ▸ h)).le (by norm_num)
abbrev bySide : Code := Cost.pick (.comp .fst .snd) [byTag (moveReplies heldZero), byTag secReplies] 0
theorem no_beneath (hb : 2 ^ 10 ≤ b) : Refuses E (beneathPort (G := G) β φ b ideal) Beneath.isOra noBeneath bySide := by
  rintro (x | x) _ hx ⟨_, ⟨⟩, ⟨u, hu, rfl⟩, -⟩
  · exact Ev.le (Ev.pick (k := 0) (m := 3) rfl rfl (same_tag (v := u) rfl (step_reply (b := b) (by omega) hx hu))) (by decide)
  · exact Ev.le (Ev.pick (k := 1) (m := 3) rfl rfl (same_tag (v := u) rfl (sec_reply hb hx hu))) (by decide)
theorem size_none : (byTag (moveReplies (num 0))).size ≤ 2 ^ 18 ∧ (byTag secReplies).size ≤ 160000 ∧ bySide.size ≤ 2 ^ 18 := by
  have key (a b : Val) : (byTag (repliesOf a b ++ [pair a (pair (num 0) hush)])).size ≤ 3 * a.size + b.size + 500 := by
    refine (size_tags _ 0 (by simp [repliesOf])).trans ?_
    simp only [repliesOf, tuple, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, List.cons_append,
      List.nil_append, List.foldr, Val.size, Nat.size_zero, Nat.size_one]
    omega
  have s : (byTag secReplies).size ≤ 160000 := (key ..).trans (by have := size_zeros; rw [size_blank, Val.size]; omega)
  have t : (byTag (moveReplies heldZero)).size ≤ 400 := by decide +kernel
  refine ⟨by decide +kernel, s, ?_⟩
  simp only [Cost.pick, Code.size, Nat.size_zero, Nat.zero_add, Nat.size_one] at s t ⊢
  omega

/-! ## The length of a move -/
theorem common_size {r : Broadcast G} (h : common β r w) : w.size ≤ 2 ^ 41 + 2 * β := by
  obtain ⟨a, b, c, d, e, f, g, i, j, rfl, ha, hb, hc, hd, he, ⟨hf, hf'⟩, hg, hi, y, -, hj⟩ := h
  have := ha.1.2; have := hb.1.2; have := hc.1; have := hd.1; have := hg.1
  have : e.size = 8 * 64 + 2 := he ▸ fn_size r.sid
  have : f.size ≤ 2 ^ 10 := hf ▸ range_size hf'
  have := hi.1.2; have := hj.2; clear he hf
  simp only [size_tuple, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]; omega
theorem priv_size [Fair G] {p : Private G} (h : priv p w ∨ privE p w) : w.size ≤ 2 ^ 45 + 2 ^ 41 := by
  rcases h with h | h <;> obtain ⟨a, b, c, rfl, ha, hb, rfl, hc⟩ := h
  all_goals
    have := ha.2; have := hb.1.1; have := hb.2.1.1; have := set_size p.spoiled
    have : b.size = b.fst.size + b.snd.size + 1 := congrArg Val.size hb.2.2
    rw [size3]; omega
theorem move_size [Fair G] {x : Move G} (h : moveCall β x w) : w.size + 91 ≤ moveFee ⟨2 ^ 46 + 2 ^ 5 * β, 0, 0, 2 ^ 29 + 2 ^ 3 * β⟩ x := by
  rcases x with ⟨j, t⟩ | _ | _ | _ | z | _ | _ | _ <;> simp only [moveFee]
  · obtain ⟨a, rfl, b⟩ := h; have := b.1.2; have := tag_size 1; have := seat_size j; rw [size3]; omega
  · obtain ⟨a, b, d, rfl, ha, hb, hd⟩ := h
    have := ha.2; have := common_size hb; have := priv_size (.inr hd); have := tag_size 2; rw [size4]; omega
  · have := tagged h.1; have := h.2.2; omega
  · obtain rfl : w = _ := h; have := tag_size 4; rw [size1]; omega
  · have := ora_size h; unfold big at this; omega
  · obtain ⟨a, b, d, rfl, ha, hb, hd⟩ := h
    have := ha.2; have := common_size hb; have := priv_size (.inl hd); have := tag_size 6; rw [size4]; omega
  · obtain ⟨a, b, d, rfl, ha, hb, hd⟩ := h
    have := ha.2; have := hb.2; have := hd.2; have := tag_size 7; rw [size4]; omega
  · obtain rfl : w = _ := h; have := tag_size 5; rw [size1]; omega
theorem resends_act [Fair G] {ψ : Fees} (h : ψ.move + 2 ^ 46 + 2 ^ 5 * β ≤ φ.move) (h' : ψ.ora + 2 ^ 29 + 2 ^ 3 * β ≤ φ.ora) :
    Resends E (actPort (G := G) β φ b) (actPort β ψ b) .id := resends_id fun x v u => by
  rcases x with x | j
  · have := move_size u
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [moveFee] at this ⊢ <;> omega
  · obtain rfl : v = _ := u
    have := tag_size 10; have := seat_size j
    change _ + ((num 10).size + (code j).size + 1) + _ ≤ φ.move; dsimp only; omega
end MoulinMajority.Adaptive.OnBytes.Code
