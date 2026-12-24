import Refine.Nunatak.Proof.Keygen.Game.Sent
import Refine.Nunatak.Proof.Keygen.Game.Model
/-! # The relation between a run on the code, the relay's note and the model's run, and the step on one input -/
noncomputable section
namespace Refine.Nunatak.Keygen.Game
open Classical Function Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen

section Stops
variable {H : Hashes} {own : Bytes} {st : State H} {box : Outbox field (kem H)} {r : ℕ} {j : Party}
theorem absent (s : st.stage = r + 1) (z : j ≠ st.me) (lo : r < 2) (b : box j = none) :
    run H own (st.step noExt expandA box) = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun _ e => ?_
  obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
  · obtain ⟨_, x⟩ := hello_step s e j z; cases b.symm.trans x
  · obtain ⟨_, x⟩ := cts_step s e j z; cases b.symm.trans x
theorem junk (s : st.stage = r + 1) (z : j ≠ st.me) (lo : r < 2) (b : box j = some (if r = 1 then .hello default else .cts [])) :
    run H own (st.step noExt expandA box) = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun _ e => ?_
  obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
  · obtain ⟨_, x⟩ := hello_step s e j z; cases b.symm.trans x
  · obtain ⟨_, x⟩ := cts_step s e j z; cases b.symm.trans x
theorem inbox_early (s : st.stage = r + 1) (z : j ≠ st.me) (lo : r < 2) (w : Party → Bytes) : inbox H own st w j =
    some (if r = 0 then (if KeyRefused H own j st.me (w j) then .cts [] else .hello (read32 (w j), blocksAt (w j) 32 (2 - j.val)))
      else .cts (blocksAt (w j) 0 j.val)) := by
  rw [inbox, if_neg z, s]
  obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
  · exact (apply_ite some ..).symm
  · rfl
/-- One step on the broadcasts x of the corrupt party and y of the other honest party. -/
theorem early_step {c i : Party} {ρ : Roles} (me : st.me = i) (ro : st.roles = ρ) (s : st.stage = r + 1) (lo : r < 2) (z : i ≠ c)
    {x y : Bytes} (ly : y.length = messageLength ρ r (third i c) i) (ky : r = 0 → ¬ KeyRefused H own (third i c) i y)
    (bh : box (third i c) = some (if r = 0 then .hello (read32 y, blocksAt y 32 (2 - (third i c).val))
      else .cts (blocksAt y 0 (third i c).val))) (bi : box i = none)
    (bc : box c = some (if x.length = messageLength ρ r c i then (if r = 0 then (if KeyRefused H own c i x then .cts []
      else .hello (read32 x, blocksAt x 32 (2 - c.val))) else .cts (blocksAt x 0 c.val)) else if r = 1 then .hello default else .cts []))
    (early) : (next H own st early (.ofNat 256 (r + 1) :: (List.finRange 3).flatMap fun j =>
      if j = c then x else if j = third i c then y else [])).toOption = run H own (st.step noExt expandA box) := by
  subst me ro
  obtain ⟨n₁, n₂, -⟩ := third_ne z
  obtain ⟨w, hw⟩ : ∃ w : Party → Bytes, w = fun j => if j = c then x else if j = third st.me c then y else [] := ⟨_, rfl⟩
  have wc : w c = x := by simp [hw]
  have wh : w (third st.me c) = y := by simp [hw, n₂]
  have len (j) (a : j ≠ c) : (w j).length = messageLength st.roles r j st.me := by
    rcases honest_cases z a with rfl | rfl
    · simp [hw, a, n₁.symm, messageLength, bodyLength]
    · rw [wh, ly]
  rw [← hw]
  change (next H own st early (inputOf r w)).toOption = _
  by_cases lx : x.length = messageLength st.roles r c st.me
  swap
  · obtain ⟨_, o⟩ := opened_long (own := own) s (c := c) (by rwa [wc]) len
    rw [next_error o, junk s z.symm lo (by rw [bc, if_neg lx])]
  have o := opened_parts (own := own) (w := w) s (by omega) fun j => by
    by_cases a : j = c
    · rw [a, wc, lx]
    · exact len j a
  rw [if_pos lo] at o
  rw [next_ok o]
  refine congrArg (fun b => run H own (st.step noExt expandA b)) (funext fun j => ?_)
  by_cases a : j = c
  · rw [a, inbox_early s z.symm lo, bc, if_pos lx, wc]
  rcases honest_cases z a with rfl | rfl
  · rw [inbox, if_pos rfl, bi]
  · rw [inbox_early s n₁ lo, bh, wh]
    split
    · rw [if_neg (ky ‹_›)]
    · rfl
theorem late_at {c i : Party} {ρ : Roles} (me : st.me = i) (ro : st.roles = ρ) (three : 3 ≤ st.stage) (l : st.stage ≤ 9) (z : i ≠ c)
    (x early : Bytes) : (next H own st early x).toOption =
    ((arriveOn H own st (st.stage - 1) c (senders ρ (st.stage - 1) i x c)).bind fun a =>
      (arriveOn H own st (st.stage - 1) (third i c) (senders ρ (st.stage - 1) i x (third i c))).map fun b =>
        Engine.Keygen.Wire.pairUp c i a b).bind fun box => run H own (st.step noExt expandA box) := by
  subst me ro
  exact late_step (by omega) (by omega) (by omega) z x early
theorem unwrap_at {i : Party} (me : st.me = i) (x : Bytes) : unwrapOn H own st r j x =
    if x.length = bodyLength st.roles r j i + 32 then (readBody st.roles r j i (plainIn H st r j x)).bind fun b =>
      (run H own (headsFrom (st.keep r j b) r j)).bind fun hd => if x.drop (x.length - 32) = tagOn H st r j i
        (headBytes H (.body hd b) ++ plainIn H st r j x) then some (.body hd b) else none else none := by
  subst me
  simp only [unwrapOn, run_headsFrom]
  rfl
end Stops

variable {B : Hashes} {Yb : Type} (C : Outside B) (T : Tables B) (F : Str32 → Name → Rec Yb × KRec field) (c : Party)
abbrev hashesAt (t : Table B) (i : Party) : Hashes := hashes T (t.coins i) C (t.fresh i)
abbrev seedAt (t : Table B) (i : Party) : Bytes := seedOf T (t.coins i) C (t.fresh i)
variable (B) in
/-- The bytes y are the broadcast out of party i in round r, with keys that ML-KEM takes. -/
def Cast (ρ : Roles) (r : ℕ) (i : Party) (out : Outbox field (kem B)) (y : Bytes) : Prop := ∀ j ≠ i,
  y.length = messageLength ρ r i j ∧
  out j = some (if r = 0 then .hello (read32 y, blocksAt y 32 (2 - i.val)) else .cts (blocksAt y 0 i.val)) ∧
  (r = 0 → i < j → ∀ m : Bytes, m.length = 32 → B.encaps ((y.drop (32 + 1568 * (j.val - i.val - 1))).take 1568) m ≠ none)
/-- The phase of an honest party in the state st. -/
def PhaseAt (H : Hashes) (own : Bytes) (st : State H) : Phase → Prop
  | .live x => Holds H own x st ∧ st.stopped = false
  | .kept y => (∃ sh ∈ st.kept, IsShare H y st sh) ∧ st.done
  | .stopped => st.kept = none ∧ st.done
structure Match (t : Table B) (n : Note) (R : Run field (kem B) (Rec Yb)) : Prop where
  roles : t.roles = R.roles ∧ n.roles = R.roles
  coins : t.coins = R.coins
  self : ∀ i ≠ c, (R.party i).me = i ∧ (R.party i).roles = R.roles ∧ Fit (R.party i) ∧ n.stage i = (R.party i).stage
  phase : ∀ i ≠ c, PhaseAt (hashesAt C T t i) (seedAt C T t i) (R.party i) (t.phase i)
  sent : ∀ i ≠ c, ∀ r < 2, (t.sent r i).elim (R.sent r i = fun _ => none) (Cast B R.roles r i (R.sent r i))
def Inv (w : World B) (N : List Note) (rs : Runs B Yb) : Prop := N.length = w.runs.length ∧ rs.length = w.runs.length ∧
  ∀ (k : ℕ) t n R, w.runs[k]? = some t → N[k]? = some n → rs[k]? = some R → Match C T c t n R
/-- The input of party i at the stage s. -/
def inputAt (t : Table B) (i : Party) (s : ℕ) (z : Bytes) (honest : Bool) : Bytes :=
  if s = 0 then [] else if 3 ≤ s then z else (if honest then t.sent (s - 1) (third i c) else none).elim [] fun y =>
    .ofNat 256 s :: (List.finRange 3).flatMap fun j => if j = c then z else if j = third i c then y else []

variable [Fintype Yb] [Nonempty Yb] {C T F c} {t : Table B} {n : Note} {R : Run field (kem B) (Rec Yb)} {i : Party}
  (E : Expands B F) (M : Match C T c t n R) (z : i ≠ c)
include E M z
theorem step_eq (box) : run (hashesAt C T t i) (seedAt C T t i) (PState.step (R.party i) noExt expandA box) =
    ev (ans T F (R.coins i)) ((R.party i).step noExt expandA box) :=
  M.coins ▸ run_eq E (only_step (ext := noExt) (expand := expandA) (M.self i z).2.2.1 box).safe
theorem arrive_eq (j o) : arriveOn (hashesAt C T t i) (seedAt C T t i) (R.party i) ((R.party i).stage - 1) j o = arriveAt T F R i j o := by
  obtain ⟨me, -, fit, -⟩ := M.self i z
  rcases o with _ | x
  · rfl
  refine congrArg (Option.map some) ((unwrap_at (H := hashesAt C T t i) me x).trans (if_ctx_congr .rfl (fun l => ?_) fun _ => rfl))
  have p := plain_links (C := C) (T := T) (cs := t.coins i) (n := t.fresh i) (st := R.party i) (r := (R.party i).stage - 1) (j := j)
    (w := x) (by omega)
  generalize plainIn (hashesAt C T t i) (R.party i) ((R.party i).stage - 1) j x = m at p ⊢
  subst p
  refine Option.bind_congr fun b e => ?_
  have k := run_eq (C := C) (T := T) (cs := t.coins i) (n := t.fresh i) E
    (safe_headsFrom (H := B) (fit.1.keep ((R.party i).stage - 1) j (readBody_fits e)) ((R.party i).stage - 1) j)
  refine congrArg₂ Option.bind (k.trans (by rw [M.coins])) (funext fun hd => ?_)
  exact if_congr (Eq.congr_right (tag_links _)) rfl rfl
/-- **The crate's step on its input is the model's step on what the relay gives.** -/
theorem same_step (P : Points B T) (K : Takes B) (l : (R.party i).stage ≤ 9) (x : Bytes) (honest : Bool) (early) :
    (next (hashesAt C T t i) (seedAt C T t i) (R.party i) early (inputAt c t i (R.party i).stage x honest)).toOption =
      stepOf T F c R i (some (broadcast B c R.roles ((R.party i).stage - 1) i x)) honest
        (senders R.roles ((R.party i).stage - 1) i x) := by
  obtain ⟨me, ρ, -, -⟩ := M.self i z
  obtain ⟨n₁, n₂, -⟩ := third_ne z
  unfold stepOf
  by_cases three : 3 ≤ (R.party i).stage
  · rw [if_neg (show ¬ (R.party i).stage ≤ 2 by omega), show inputAt c t i (R.party i).stage x honest = x from
      (if_neg (by omega)).trans (if_pos three)]
    exact (late_at (H := hashesAt C T t i) me ρ three l z x early).trans (congrArg₂ Option.bind (congrArg₂ Option.bind
      (arrive_eq E M z ..) (funext fun a => congrArg (Option.map _) (arrive_eq E M z ..))) (funext (step_eq E M z)))
  rw [if_pos (show (R.party i).stage ≤ 2 by omega)]
  refine Eq.trans ?_ (step_eq E M z _)
  by_cases s : (R.party i).stage = 0
  · rw [show inputAt c t i (R.party i).stage x honest = [] from if_pos s]
    exact (next_ok (opened_zero (H := hashesAt C T t i) s)).trans (congrArg _ (zero_step (H := hashesAt C T t i) s _))
  obtain ⟨r, s⟩ : ∃ r, (R.party i).stage = r + 1 := ⟨(R.party i).stage - 1, by omega⟩
  have lo : r < 2 := by omega
  have e : (R.party i).stage - 1 = r := by omega
  rw [e]
  generalize hb : inboxOf c R i (some (broadcast B c R.roles r i x)) honest = box
  have bh : box (third i c) = if honest then R.sent r (third i c) i else none := by
    simp [← hb, inboxOf, n₂, s, show r + 1 ≤ 2 by omega]
  have S := M.sent _ n₂ r lo
  have input : inputAt c t i (R.party i).stage x honest = (if honest then t.sent r (third i c) else none).elim [] fun y =>
      .ofNat 256 (r + 1) :: (List.finRange 3).flatMap fun j => if j = c then x else if j = third i c then y else [] := by
    rw [inputAt, if_neg (by omega), if_neg three, e, s]
  rw [input]
  rcases g : (if honest then t.sent r (third i c) else none) with _ | y
  · have b : box (third i c) = none := by
      rw [bh]
      split at g
      · rw [g] at S; rw [if_pos ‹_›, show R.sent r (third i c) = _ from S]
      · rw [if_neg ‹_›]
    exact (next_error (opened_nil (H := hashesAt C T t i) (s ▸ r.succ_ne_zero))).trans
      (absent (H := hashesAt C T t i) s (n₁.trans_eq me.symm) lo b).symm
  have hon : honest = true := by by_contra a; rw [if_neg a] at g; cases g
  rw [if_pos hon] at g bh
  rw [g] at S
  obtain ⟨ly, sy, ky⟩ := S i n₁.symm
  have bi : box i = none := by simp [← hb, inboxOf, z, n₁.symm]
  have bc : box c = some (broadcast B c R.roles r i x) := by simp [← hb, inboxOf]
  refine early_step (H := hashesAt C T t i) me ρ s lo z ly (fun a k => ky a k.1 _ (coins_length C P ..) k.2) (bh.trans sy) bi
    (bc.trans (congrArg some ?_)) early
  unfold broadcast
  obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
  · by_cases lx : x.length = messageLength R.roles 0 c i
    · rw [if_neg (by omega), if_pos lx, if_pos rfl]
      exact if_congr ⟨fun k => (k.resolve_left (not_not.2 lx)).imp id (K.2 _ _ _ List.length_replicate (coins_length C P ..)),
        fun k => .inr ⟨k.1, K.2 _ _ _ (coins_length C P ..) List.length_replicate k.2⟩⟩ rfl rfl
    · rw [if_neg (by omega), if_pos (.inl lx), if_neg lx]; rfl
  · rfl

end Refine.Nunatak.Keygen.Game
