import MoulinProg.SRead
import MoulinProg.STag
import MoulinProg.SSeal
import MoulinProg.SEng
import MoulinProg.SParts
import MoulinProg.SActs
import MoulinProg.SFrame
/-! Facts for the entries close and handed. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)
namespace Cl
variable {o : Ops} {W : Num → Com} {U : Setup} {P : SP} {pub sec : Vec}

theorem over_dead (h : P.dead = true) : Over U P := fun _ _ _ _ => by unfold call; exact if_pos h
theorem stay {e : Moulin.Entry} {r : Res} {a : Bytes} (h : State eng W U o P pub sec) (hr : r = still P) (ha : a = pub.toList) :
    Acts W (Rep eng W U o) e (pub.toList, sec.toList) r [.commit (a, sec.toList), .reply [] []] := by
  subst hr ha
  exact acts_still h
theorem nil_of (h : pub.size = 0) : [] = pub.toList := (List.eq_nil_of_length_eq_zero (length_toList'.trans h)).symm
theorem idle {a : Bytes} (h : Rep eng W U o none (pub.toList, sec.toList)) (ha : a = pub.toList) :
    Idle (Rep eng W U o) (pub.toList, sec.toList) [.commit (a, sec.toList), .reply [] []] := by
  subst ha
  exact idle_of h.1 h
theorem head_rd (h : pub.toList.headD 0 = 0) : rd pub 0 = 0 := by
  rw [← getD_toList]; revert h; cases pub.toList <;> exact id
/-- The call reveals one word list, ends the process and replies. -/
theorem kill {e : Moulin.Entry} {s : Store} {a : RAns K} {w x b : Bytes} {p' s' : Vec} (h0 : rd p' 0 = 6) (hs : 0 < p'.size)
    (h1 : [w] <+: shown e a) (h2 : x = outOf a) (hb : b = []) (h3 : ∀ d n k y, a ≠ .report d n k y)
    (hz : ∀ n, rd s' n = 0 := by exact fun _ => rd_zeros) :
    Acts W (Rep eng W U o) e s (a, { P with dead := true }, none) [.reveal w, .commit (p'.toList, s'.toList), .reply x b] := by
  subst h2 hb
  exact acts_of (s' := (p'.toList, s'.toList)) [w] h1 rfl nofun ⟨.inl ⟨hs, .inr h0, over_dead rfl⟩, .ended (.inr h0) hz⟩ (fun d n k y c => absurd c (h3 d n k y))
    fun pk c => absurd c (not_born (a := p') (by omega) pk)
theorem nil0 {a : Vec} {x : Nat} : (slice a x 0).toList = [] := by rw [slice_zero]
theorem close_still {inp msg : Bytes} (h : State eng W U o P pub sec) (c : rd pub 0 ≠ 2 ∨ inp ≠ []) : call o U P .close inp msg = still P := by
  rcases h.1 with h | ⟨_, h⟩
  · exact h.2.2 ..
  unfold call
  dsimp only
  split
  · rfl
  split
  · next hr hc =>
    split
    · next e =>
      rcases h with h | h | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h | h⟩
      · rw [h.2.2.2.fresh.1] at hr; cases hr
      · exact absurd h.1 (c.resolve_right fun x => x e)
      · rw [h.post.cs_eq] at hc; cases hc
      · obtain ⟨_, _, g⟩ := h.2; obtain ⟨_, _, _, x, _⟩ := g.batch; rw [x] at hc; cases hc
      · exact absurd h.1 ‹_›
    · rfl
  · rfl
theorem running (h : State eng W U o P pub sec) (c : rd pub 0 = 2) :
    Pub eng W U P pub sec ∧ Live U P pub sec ∧ ∃ rid J, Keyed U P rid pub sec ∧ Running eng U o P rid J pub sec := by
  rcases h.1 with h | ⟨p, h | h | h | h⟩
  · omega
  · omega
  · exact ⟨p, h.2.1, h.2.2.2⟩
  · omega
  · omega
theorem call_close {rid : Y} {msg : Bytes} (a : P.dead = false) (b : P.rid = some rid) (c : P.cs = none) :
    call o U P .close [] msg = close o U P rid := by
  unfold call
  dsimp only
  rw [if_neg (by rw [a]; decide), b, c]
  exact if_pos rfl
theorem encM_nil : encM ({}, []) = [] := by simp [encM, body, encP, encQ, E2E.Vec.nil]
theorem seeds_flat {ks : Vec} (h : ks.size = 67872) : ∀ c, c ≤ 64 → ((List.range c).map (seedAt ks)).flatten = (slice ks 34080 (64 * c)).toList
  | 0, _ => by rw [Nat.mul_zero, nil0]; rfl
  | c + 1, hc => by
    rw [List.range_succ, List.map_append, List.flatten_append, seeds_flat h c (by omega), Nat.mul_succ, toList_slice_add]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, seedAt, cut, toList_slice]
theorem span_succ {R : Par} {k : Nat} (hk : k < R.places.length) : span R 0 (k + 1) = span R 0 k ++ [R.places[k]] := by
  simp only [span, List.drop_zero]; exact List.take_succ_eq_append_getElem hk
/-- The run keys toward the first k places. -/
def rks (R : Par) (i : Place) (ks : Vec) (k : Nat) : Bytes := (((span R 0 k).filter (· ≠ i)).map (rkAt ks)).flatten
theorem rks_same {R : Par} {i : Place} {ks : Vec} {k : Nat} (hk : k < R.places.length) (e : R.places[k] = i) : rks R i ks (k + 1) = rks R i ks k := by
  simp [rks, span_succ hk, List.filter_append, e]
theorem rks_next {R : Par} {i : Place} {ks : Vec} {k : Nat} (hk : k < R.places.length) (e : R.places[k] ≠ i) :
    rks R i ks (k + 1) = rks R i ks k ++ (slice ks (17696 + 64 * (R.places[k]).val) 64).toList := by
  simp [rks, span_succ hk, List.filter_append, e, rkAt, cut, toList_slice]
theorem has_more {a b : Vec} {y l : Nat} {t : Bytes} (h : Has a y t) (e : l = t.length) (hs : y + l + b.size ≤ a.size) :
    Has (splice a (y + l) b) y (t ++ b.toList) := by
  subst e
  exact has_append.2 ⟨h.move (by rw [size_splice]; exact h.1) fun k hk => rd_splice_out (by omega), Has.splice hs⟩
theorem has_start {a b : Vec} {y n : Nat} (hn : n = 48) (hs : y + 48 + b.size ≤ a.size) :
    Has (splice (splice a y (Lang.zeros n)) (y + 48) b) y (List.replicate 48 0 ++ b.toList ++ []) := by
  subst hn
  rw [List.append_nil]
  exact has_more (toList_zeros (n := 48) ▸ Has.splice (by rw [size_zeros]; omega)) (by simp) (by rw [size_splice]; exact hs)
theorem seal_run (T : Tied O o) (R : Par) (y : Y) (keys : List Bytes) (sx sk ks hd th : Vec) (n g x l : Nat) (e0 : n = R.places.length)
    (e1 : g = (R.places.filter (· ≠ P.i)).length) (e2 : l = (plain ({}, []) keys).length)
    (h : Params R P.i hd) (hn : n ≤ 256) (hk : ks.size = 67872 ∧ Bnd ks 256) (hs : sk.size = 48) (ht : th.toList = bytesOf y)
    (bs : Bnd sx 256) (sz : sx.size < 2 ^ 40) (pk : ∀ j ∈ R.places, j ≠ P.i → pkAt ks j = P.pk j)
    (text : Has sx (x + 112 * g) (plain ({}, []) keys) ∧ l ≤ 2 ^ 25) :
    j_seal.Does O [0, n, g, 1, 1, x, l] [sx, sk, ks, hd, th] fun _ out =>
      let G := R.places.filter (· ≠ P.i); let s := outOf (sealed o P y true G G ({}, []) keys)
      (out 0).size = sx.size ∧ Has (out 0) x s ∧ s.length = 112 * g + l := by
  have e : span R 0 R.places.length = R.places := by simp [span]
  subst e0 e1 e2
  have := j_seal.spec O T R P y true true ({}, []) keys sx sk ks hd th 0 R.places.length x h (by omega) hn hk hs ht bs sz (by rw [e]; exact pk)
    (by rw [e]; exact text)
  rw [e] at this
  exact this.mono fun _ _ k => ⟨k.1, k.2.2.1, k.2.2.2.1⟩
end Cl
end Threshold.JPf
