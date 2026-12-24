import Graupel.Keygen.Links.Witness.Spec
import Graupel.Keygen.Whole.Witness.RelayRound
/-! # The key store and the steps of a party, for fixed answers of the oracles and of the secret streams -/
noncomputable section
namespace Graupel.Keygen.Links.Relay
open Classical Finset Function Common Common.Threshold Whole
open MoulinUnaided (Bits shareBits shareBits_injective)
open Graupel.Control (Sure sure_bind sure_map sure_serve_bind)

/-- The fixed answers, the size of the committee, the names of the keys, the echoes that are cut, and whether the parties pad. -/
structure Store (Λ : Tools) where
  (g : (z : Public ⊕ Λ.Secret Λ.Name Λ.Hist) → Two Public.Ans (Tools.Secret.Ans Λ) z) (N : ℕ) (names : Party → Party → Λ.KeyName)
  (mark : Echoed → Prop) (pads : Prop)
variable {Λ : Tools} {α β : Type}
def cutting (mark : Echoed → Prop) (pads : Prop) : (x : Prim Λ) → Steps Λ x.Ans
  | .test i j e h t => if mark e then pure True else prim (.test i j e h t)
  | .pad i ι h x => if pads then prim (.pad i ι h x) else pure x
  | x => prim x
def lower (cut : (x : Prim Λ) → Steps Λ x.Ans) : (z : (Oracle ⊕ Stream) ⊕ Prim Λ) → Steps Λ (Two (Two Oracle.Ans Stream.Ans) (Prim.Ans Λ) z)
  | .inl z => .ask (.inl z) .ret | .inr z => cut z
/-- The values v at the parties that c marks. -/
def pick [Zero α] (c : Party → Prop) (v : Party → α) (j : Party) : α := if c j then v j else 0
theorem pick_pos [Zero α] {c : Party → Prop} {v : Party → α} {j} (h : c j) : pick c v j = v j := if_pos h
theorem pick_neg [Zero α] {c : Party → Prop} {v : Party → α} {j} (h : ¬ c j) : pick c v j = 0 := if_neg h
namespace Store
variable (K : Store Λ)
def shown (z : Oracle ⊕ Stream) : Two Oracle.Ans Stream.Ans z := K.g (.inl (.inl z))
def hash (x : Digest × Party × Digest) : Vow := K.g (.inl (.inr x))
def str (i j : Party) (x : Input Λ.Name Λ.Hist) : Lines := K.g (.inr (.inl ((K.names i j, min i j, max i j), x)))
def coins (x : Λ.Drawn Λ.Hist) : Coins := K.g (.inr (.inr x))
def zero (i : Party) (ι : ℕ) (h : Λ.Hist) : Padded :=
  ∑ j, signed i j (pick (Peer K.N i) (fun j => (K.str i j (min i j, max i j, .pad ι h)).1) j)
/-- Both parties of a pair read one stream. -/
def Fair : Prop := ∀ i j : Party, i.val < K.N → j.val < K.N → ∀ x, K.str i j x = K.str j i x
/-- Each result of the program over the key store meets P. -/
def Runs (p : Steps Λ α) (w : Ring Λ) (P : α → Ring Λ → Prop) : Prop :=
  Sure K.g ((p.via (lower (cutting K.mark K.pads))).serve (below Λ K.N ∅) w) fun r => P r.1 r.2
/-- The program returns a and leaves the key store as it is. -/
def Gives (w : Ring Λ) (p : Steps Λ α) (a : α) : Prop := K.Runs p w fun x w' => x = a ∧ w' = w
variable {K} {w : Ring Λ} {p : Steps Λ α} {a : α}
theorem Runs.mono {P P' : α → Ring Λ → Prop} (h : K.Runs p w P) (l : ∀ a w, P a w → P' a w) : K.Runs p w P' := Sure.mono h fun _ => l _ _
theorem runs_bind {f : α → Steps Λ β} {P} : K.Runs (p >>= f) w P ↔ K.Runs p w fun a w' => K.Runs (f a) w' P := by
  unfold Runs; rw [via_bind]; exact sure_serve_bind
theorem runs_map {f : α → β} {P} (h : K.Runs p w fun a => P (f a)) : K.Runs (f <$> p) w P := runs_bind.2 h
theorem Gives.runs {P : α → Ring Λ → Prop} (h : K.Gives w p a) (h' : P a w) : K.Runs p w P := h.mono fun _ _ e => e.1 ▸ e.2 ▸ h'
theorem Gives.next {f : α → Steps Λ β} {P} (h : K.Gives w p a) (h' : K.Runs (f a) w P) : K.Runs (p >>= f) w P := runs_bind.2 (h.runs h')
theorem Gives.map (h : K.Gives w p a) {f : α → β} {b} (e : f a = b) : K.Gives w (f <$> p) b := h.next ⟨e, rfl⟩
theorem gives_pure : K.Gives w (pure a) a := ⟨rfl, rfl⟩
theorem Gives.last {f : α → β} (h : K.Gives w p a) : K.Gives w (p >>= fun x => pure (f x)) (f a) := h.map rfl
theorem gives_ite {c : Prop} {_ : Decidable c} {p' a'} (h : c → K.Gives w p a) (h' : ¬ c → K.Gives w p' a') :
    K.Gives w (if c then p else p') (if c then a else a') := by
  split_ifs with e
  exacts [h e, h' e]
theorem runs_pos {c : Prop} {_ : Decidable c} {p' P} (h : c) (h' : K.Runs p w P) : K.Runs (if c then p else p') w P := by rwa [if_pos h]
theorem runs_neg {c : Prop} {_ : Decidable c} {p' P} (h : ¬ c) (h' : K.Runs p w P) : K.Runs (if c then p' else p) w P := by rwa [if_neg h]
theorem Gives.branch {c : Prop} {_ : Decidable c} {p'} {f : α → Steps Λ β} {P} (h : K.Gives w (if c then p else p') a)
    (h' : K.Runs (f a) w P) : K.Runs (if c then p >>= f else p' >>= f) w P := by
  split_ifs at h ⊢ <;> exact h.next h'
theorem gives_each {n : ℕ} {f : Fin n → Steps Λ α} {v : Fin n → α} (h : ∀ i, K.Gives w (f i) (v i)) : K.Gives w (each n f) v := by
  induction n with
  | zero => exact ⟨Subsingleton.elim .., rfl⟩
  | succ n ih => exact (h 0).next ((ih fun i => h i.succ).next ⟨Fin.cons_self_tail v, rfl⟩)
theorem gives_among [Zero α] {c : Party → Prop} {f : Party → Steps Λ α} {v : Party → α} (h : ∀ j, K.Gives w (f j) (v j)) :
    K.Gives w (among c f) (pick c v) := gives_each fun j => gives_ite (fun _ => h j) fun _ => gives_pure
theorem gives_code {p : Whole.Code α} (h : Sure K.shown p (· = a)) : K.Gives w (p.via fun z => .ask (.inl z) .ret) a := by
  induction p with
  | ret _ => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask z k ih => exact ih _ h

/-! ## Single calls -/
theorem runs_prim {x : Prim Λ} {P} (e : cutting K.mark K.pads x = prim x) (h : Sure K.g (Ring.answer K.N ∅ x w) fun r => P r.1 r.2) :
    K.Runs (prim x) w P := by
  unfold Runs
  rw [show (prim x).via (lower (cutting K.mark K.pads)) = prim x from (via_call ..).trans e]
  exact sure_bind.2 h
theorem gives_coins {x : Prim Λ} {y} {f : Coins → x.Ans} (e : cutting K.mark K.pads x = prim x)
    (e' : Ring.answer K.N ∅ x w = (fun l => (f l, w)) <$> Ring.coins y) : K.Gives w (prim x) (f (K.coins y)) :=
  runs_prim e (e' ▸ ⟨rfl, rfl⟩)
theorem gives_masks (i s) : K.Gives w (prim (.masks i s)) (K.coins (.masks s i)).1 := gives_coins (x := .masks i s) (f := (·.1)) rfl rfl
theorem gives_errors (i h) : K.Gives w (prim (.errors i h)) (K.coins (.errors h.1 i h)).2.1 :=
  gives_coins (x := .errors i h) (f := (·.2.1)) rfl rfl
theorem gives_coinKey (i h r) : K.Gives w (prim (.coinKey i h r)) (K.coins (.coinKey i h r)).2.2.2 :=
  gives_coins (x := .coinKey i h r) (f := (·.2.2.2)) rfl rfl
theorem gives_hash (x) : K.Gives w (prim (.G x)) (K.hash x) := runs_prim (x := .G x) rfl ⟨rfl, rfl⟩
section
variable {i j : Party} (hw : w.names i = K.names i)
include hw
theorem sure_stream (j x) : Sure K.g (w.stream ∅ i j x) (· = K.str i j x) := by
  rw [Ring.stream, if_neg (notMem_empty j), hw]; rfl
theorem sure_zero (ι h) : Sure K.g (w.zeroShare K.N ∅ i ι h) (· = K.zero i ι h) := by
  refine Sure.image (Graupel.Control.sure_each_eq fun j => ?_)
  unfold pick
  split_ifs
  exacts [(sure_stream hw ..).image, rfl]
theorem gives_line {x : Prim Λ} {y} {f : Lines → x.Ans} (e : cutting K.mark K.pads x = prim x)
    (e' : Ring.answer K.N ∅ x w = (fun l => (f l, w)) <$> w.stream ∅ i j y) : K.Gives w (prim x) (f (K.str i j y)) :=
  runs_prim e (e' ▸ (sure_stream hw j y).next ⟨rfl, rfl⟩)
theorem gives_tag (j e h) : K.Gives w (prim (.tag i j e h)) (K.str i j (i, j, .tag e h)).2.2 :=
  gives_line hw (x := .tag i j e h) (f := (·.2.2)) rfl rfl
theorem gives_point (j b h) : K.Gives w (prim (.point i j b h))
    (K.str i j (if b then (i, j, .point h.1 h) else (j, i, .point h.1 h))).2.1 := gives_line hw (x := .point i j b h) (f := (·.2.1)) rfl rfl
theorem gives_encrypt (j h x) : K.Gives w (prim (.encrypt i j h x)) (x + (K.str i j (i, j, .encrypt h.1 h)).2.1) :=
  gives_line hw (x := .encrypt i j h x) (f := (x + ·.2.1)) rfl rfl
theorem gives_decrypt (j h x) : K.Gives w (prim (.decrypt i j h x)) (x - (K.str i j (j, i, .encrypt h.1 h)).2.1) :=
  gives_line hw (x := .decrypt i j h x) (f := (x - ·.2.1)) rfl rfl
theorem gives_stored (j s) : K.Gives w (prim (.stored i j s)) (K.str i j (min i j, max i j, .stored s)).2.2 :=
  gives_line hw (x := .stored i j s) (f := (·.2.2)) rfl rfl
theorem gives_pad (ι h x) : K.Gives w (prim (.pad i ι h x)) (x + if K.pads then K.zero i ι h else 0) := by
  split_ifs with c
  · exact runs_prim (if_pos c) ((sure_zero hw ι h).next ⟨rfl, rfl⟩)
  · unfold Gives Runs
    rw [show (prim (.pad i ι h x)).via (lower (cutting K.mark K.pads)) = pure x from (via_call ..).trans (if_neg c)]
    exact ⟨(add_zero x).symm, rfl⟩
theorem gives_test {e h t} (ok : K.mark e ∨ (K.str i j (j, i, .tag e h)).2.2 = t) : K.Gives w (prim (.test i j e h t)) True := by
  by_cases c : K.mark e
  · unfold Gives Runs
    rw [show (prim (.test i j e h t)).via (lower (cutting K.mark K.pads)) = pure True from (via_call ..).trans (if_pos c)]
    exact ⟨rfl, rfl⟩
  · exact eq_true (ok.resolve_left c) ▸ gives_line hw (x := .test i j e h t) (f := fun l => l.2.2 = t) (if_neg c) rfl
end

/-! ## Tests on a reply -/
variable (K) (T : ℕ) (s : Seat Λ)
def tags (e : Echoed) : Party → Key := pick (Peer K.N s.me) fun j => (K.str s.me j (s.me, j, .tag e s.hist)).2.2
def Tagged (e : Party → Echoed) (t : Party → Key) : Prop :=
  ∀ j, Peer K.N s.me j → K.mark (e j) ∨ (K.str s.me j (j, s.me, .tag (e j) s.hist)).2.2 = t j
/-- The tests of the channel pass. -/
def Heard (t : Party → Key) : Part → Prop
  | .digits _ => K.Tagged s (fun _ => .weights) t
  | .vows c => c s.me = s.vow ∧ K.Tagged s (fun j => .vow (c j)) t
  | .openings r => r s.me = s.opening ∧ K.Tagged s (fun j => .opening (r j)) t ∧ ∃ x : Party → Moulin.F, ∑ j with j.val < K.N, x j = 0 ∧
      ∀ j, j.val < K.N → let y := K.hash (Λ.sid s.hist.1, j, r j); s.vows j = (y.1, y.2 + shareBits (x j))
  | _ => True
def gathered : Point := s.points + ∑ j, pick (fun j => j.val < T ∧ j ≠ s.me) (fun j =>
  if s.me ∈ follows T K.N j then (K.str s.me j (j, s.me, .point s.dealt.1 s.dealt)).2.1
  else s.sealed j - (K.str s.me j (j, s.me, .encrypt s.dealt.1 s.dealt)).2.1) j
def padded (ι : ℕ) : Padded := used ι (s.share T ι + if K.pads then K.zero s.me ι s.hist else 0)
/-- The draws of an uploader with its errors, the points that it deals, and those that it seals. -/
def drawn : Draw := { s.draw with e := errors (K.coins (.errors s.hist.1 s.me s.hist)).2.1 }
def deal : Party → Point := through T K.N s.me (K.drawn s).dealt
  (pick (· ∈ follows T K.N s.me) fun j => (K.str s.me j (s.me, j, .point s.hist.1 s.hist)).2.1)
def sealed : Party → Point := pick (fun j => Peer K.N s.me j ∧ j ∉ follows T K.N s.me) fun j =>
  K.deal T s j + (K.str s.me j (s.me, j, .encrypt s.hist.1 s.hist)).2.1
/-- The padded check share, and the commitment to it with its opening. -/
def checked : Moulin.F := (s.share T 31 + K.zero s.me 31 s.hist).2.2.2
def vowed : Vow × Digest := let x := shareBits (K.checked T s); let r := (K.coins (.opening s.hist.1 s.me s.hist x)).2.2.1
  let y := K.hash (Λ.sid s.hist.1, s.me, r); ((y.1, y.2 + x), r)
def secrets : Secrets := let x := coefficientElement fun k => s.view.opened (.ok k) + s.points.1 k
  let keys := pick (Peer K.N s.me) fun j => (K.str s.me j (min s.me j, max s.me j, .stored s.hist.1)).2.2
  ⟨s.me, T, K.N, s.view.table, s.group, x, update keys s.me (K.coins (.coinKey s.me s.hist (Λ.record (x, keys)))).2.2.2⟩
variable {K T s} (hw : w.names s.me = K.names s.me)
include hw
theorem gives_tags (e) : K.Gives w (s.tagsTo K.N e) (K.tags s e) := gives_among fun _ => gives_tag hw ..
theorem gives_tested {e t} (h : K.Tagged s e t) : K.Gives w (s.tested K.N e t) True := by
  refine (gives_each (v := fun _ => False) fun j => ?_).map (eq_true fun _ => id)
  split_ifs with c
  exacts [(gives_test hw (h j c)).map (eq_false fun h => h trivial), gives_pure]
theorem gives_hear {t p} (h : K.Heard s t p) : K.Gives w (s.hear K.N t p) True := by
  cases p
  case digits => exact gives_tested hw h
  case vows => exact (gives_tested hw h.2).map (eq_true ⟨h.1, trivial⟩)
  case openings r =>
    obtain ⟨own, tag, x, sum, fit⟩ := h
    refine (gives_tested hw tag).next ((gives_each (v := fun j => some (if j.val < K.N then x j else 0)) fun j => ?_).next
      ⟨eq_true ⟨own, trivial, fun _ => rfl, (sum_filter ..).symm.trans sum⟩, rfl⟩)
    split_ifs with c
    · refine (gives_hash _).map ?_
      rw [fit j c, if_pos rfl, add_sub_cancel_left, partialInv_left shareBits_injective]
    · exact gives_pure
  all_goals exact gives_pure
theorem gives_gather : K.Gives w (s.gather T K.N) (K.gathered T s) := by
  have point (j) : K.Gives w (prim (.point s.me j false s.dealt)) (K.str s.me j (j, s.me, .point s.dealt.1 s.dealt)).2.1 :=
    gives_point hw j false _
  unfold Seat.gather gathered
  refine (gives_among fun j => gives_ite (fun _ => point j) fun _ => gives_decrypt hw j _ _).map ?_
  exact congrArg (s.points + ·) (sum_congr rfl fun _ _ => rfl)

/-! ## Messages -/
theorem gives_padded (ι) : K.Gives w (used ι <$> prim (.pad s.me ι s.hist (s.share T ι))) (K.padded T s ι) := (gives_pad hw ..).map rfl
theorem speak_plain {ι} (h : ι = 23 ∨ ι = 25 ∨ ι = 27) :
    K.Gives w (s.speak T K.N ι) ({ padded := K.padded T s ι }, { s with round := ι }) := by
  rcases h with rfl | rfl | rfl <;> exact (gives_padded hw _).last
theorem speak_rows : K.Gives w (s.speak T K.N 24) (if s.me.val < T then ({ rows := (K.drawn s).rows s.view.table, sealed := K.sealed T s },
    { s with round := 24, draw := K.drawn s, points := K.deal T s s.me }) else ({}, { s with round := 24 })) :=
  gives_ite (fun _ => (gives_errors ..).next ((gives_among fun j => gives_point hw j true s.hist).next
    (gives_among fun j => gives_encrypt hw j s.hist (K.deal T s j)).last)) fun _ => gives_pure
theorem speak_shown : K.Gives w (s.speak T K.N 26) 
    ({ padded := K.padded T s 26, shown := if s.me.val < T then s.draw.projected s.view.bits else 0 }, { s with round := 26 }) :=
  (gives_padded hw _).last
theorem speak_digits : K.Gives w (s.speak T K.N 28) ({ padded := K.padded T s 28, tags := K.tags s .weights }, { s with round := 28 }) :=
  (gives_padded hw _).next (gives_tags (s := { s with round := 28 }) hw _).last
theorem speak_list : K.Gives w (s.speak T K.N 29) ({ padded := K.padded T s 29, list := s.view.list s.points }, { s with round := 29 }) :=
  (gives_padded hw _).last
theorem speak_vow (fresh : w.vowed s.me = none) : K.Runs (s.speak T K.N 30) w fun y w' =>
    y = ({ vow := (K.vowed T s).1, tags := K.tags s (.vow (K.vowed T s).1) }, { s with round := 30, vow := (K.vowed T s).1 }) ∧
      w' = { w with vowed := update w.vowed s.me (K.vowed T s) } := by
  refine runs_bind.2 (runs_prim rfl ?_)
  simp only [Ring.answer, fresh]
  exact (sure_zero hw ..).next (gives_tags (s := { s with round := 30 }) (w := { w with vowed := update w.vowed s.me (K.vowed T s) }) hw _).last
theorem speak_opening {c} (e : w.vowed s.me = some c) : K.Gives w (s.speak T K.N 31)
    ({ opening := c.2, tags := K.tags s (.opening c.2) }, { s with round := 31, opening := c.2 }) :=
  Gives.next (a := c.2) (runs_prim rfl ⟨congrArg (Option.elim · 0 (·.2)) e, rfl⟩)
    (gives_tags (s := { s with round := 31 }) hw _).last
theorem gives_store : K.Gives w (s.store T K.N) ({ tags := K.tags s (.stored s.group) }, K.secrets T s) :=
  (gives_among fun j => gives_stored hw j s.hist.1).next ((gives_coinKey s.me s.hist _).next ((gives_tags hw _).next gives_pure))

/-! ## One step -/
omit hw in
variable (K T s) in
/-- The party with its points, once it has them. -/
def full : Seat Λ := { s with points := if s.round = 28 then K.gathered T s else s.points }
theorem runs_reply {loads p sealed t v P} (moves : Whole.Relay.Moves K.shown s.view s.round ((p.cut K.N).reply 0 0 0 0 0) v)
    (heard : K.Heard s t (p.cut K.N)) (fail : ¬ (K.full T s).Passes T K.N loads v s.round → P (none, none, { s with round := 0 }) w)
    (pass : (K.full T s).Passes T K.N loads v s.round → let s' := (K.full T s).after (p.cut K.N) sealed v
      if s.round = 31 then P (some { tags := K.tags s' (.stored s'.group) }, some (K.secrets T s'), { s' with round := 32 }) w
      else K.Runs (s'.speak T K.N (s.round + 1)) w fun y => P (some y.1, none, y.2)) :
    K.Runs (s.step T K.N loads (.reply p sealed t)) w P := by
  obtain ⟨q, e, hq⟩ := moves
  unfold Seat.step
  simp only [e]
  refine (gives_hear hw heard).next ?_
  rw [if_neg (not_not.2 trivial)]
  refine (gives_ite (fun _ => gives_gather hw) fun _ => gives_pure).branch ((gives_code hq).next ?_)
  by_cases c : (K.full T s).Passes T K.N loads v s.round
  · have := pass c
    refine runs_neg (not_not.2 c) ?_
    by_cases r : s.round = 31
    · exact runs_pos r (runs_map ((gives_store (s := (K.full T s).after (p.cut K.N) sealed v) hw).runs ((if_pos r).mp this)))
    · exact runs_neg r (runs_map ((if_neg r).mp this))
  · exact runs_pos c (fail c)
omit hw in
theorem runs_begin {loads name past keys} (r : s.round = 22) : let s' := { s with
      hist := (name, past.map .inl), draw := if s.me.val < T then masks (K.coins (.masks name s.me)).1 else s.draw }
    K.Runs (s.step T K.N loads (.begin name past (K.names s.me) keys)) w fun y w' =>
      y = (some { padded := K.padded T s' 23 }, none, { s' with round := 23 }) ∧
      w' = { w with names := update w.names s.me (K.names s.me), keys := update w.keys s.me keys } := by
  intro s'
  unfold Seat.step
  simp only [r, ne_eq, not_true, if_false]
  refine runs_bind.2 (runs_prim rfl ?_)
  refine Graupel.Control.sure_pure.2 ?_
  dsimp only
  refine Gives.branch (gives_ite (fun _ => (gives_masks ..).map rfl) fun _ => gives_pure) ?_
  exact runs_map ((speak_plain (s := s') (update_self ..) (.inl rfl)).runs ⟨rfl, rfl⟩)
end Store
end Graupel.Keygen.Links.Relay
