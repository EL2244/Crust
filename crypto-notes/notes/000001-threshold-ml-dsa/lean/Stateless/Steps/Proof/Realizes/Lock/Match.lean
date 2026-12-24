import Stateless.Steps.Proof.Realizes.Lock.Specs
import Stateless.Steps.Proof.Realizes.Lock.Cut
import Stateless.Steps.Proof.Realizes.Reads
/-! # Two runs in step: the match of the hidden streams

The match stays as the main table grows. At a view whose hidden stream is not drawn yet, a bijection of the stream keeps it: the bits
that `J` sees in the round are a one-to-one function of the stream in each game, and the bijection makes them equal. -/
noncomputable section
namespace Stateless.Steps.Ops.Fix
open Classical Finset Function Common
open Nunatak.Adder (Bit)
open Nunatak.Engine (B64)
open Stateless.Sessions (Pieces)

variable {P : Setup} (X : Fix P)
/-- **The match stays as the main table grows.** -/
theorem matchGrows : X.MatchGrows := fun _ _ _ _ _ g M =>
  ⟨M.dom, fun V h => g.names (M.named V h), fun s l views slots n y v b hn hy hJ H k => by
    have H₀ := H.back g (M.named _ k)
    obtain ⟨a, c, d⟩ := M.same s l views slots n y v b hn hy hJ H₀ k
    exact ⟨a, c, fun msg w => d msg fun m hm =>
      ⟨(w m hm).1.back g H₀ (mem_Ico.1 hm).2 (by decide), (w m hm).2.back g H₀ (mem_Ico.1 hm).2 (by decide)⟩⟩⟩

variable {T : Table P} {S S' S₂ S₂' : B64 → Option Planes} {s : Sess} {l : Dig} {views views₂ : ℕ → B64} {slots slots₂ : ℕ → Slots}
  {n n₂ m : ℕ} {y : Place} {F : Pieces} {msg msg' : Msgs P}

/-! ## Halves and shares -/
variable {X}
theorem strm_of_eq {j : Party} (e : S (views m) = S₂ (views₂ m)) (v : views m = views₂ m) :
    X.strm S j views m = X.strm S₂ j views₂ m := by unfold strm; rw [e, v]
theorem strm_of_ne {j : Party} (h : j ≠ X.J) : X.strm S j views = X.strm S₂ j views := by funext m; simp only [strm, if_neg h]
theorem canon_of_strm (e : ∀ j, ∀ m ≤ n, X.strm S j views m = X.strm S₂ j views₂ m) :
    X.canon F S s l views n = X.canon F S₂ s l views₂ n := by
  funext x; unfold canon; rw [upTo_congr (e s.S.E₁), upTo_congr (e s.S.E₂)]
/-- A half reads the streams up to the round of its wire. -/
theorem canon_of_le (h : m ≤ n) (x : Place) (k : Fin 64) (i : Fin 1536) (w : ℕ) (hw : s.C.round w ≤ m) :
    (X.canon F S s l views n x k i).getD w 0 = (X.canon F S s l views m x k i).getD w 0 := by
  have e (j : Party) : ∀ m' ≤ m, (upTo n (X.strm S j views) m').at k i = (upTo m (X.strm S j views) m').at k i := fun m' a => by
    simp only [upTo, if_pos a, if_pos (a.trans h)]
  unfold canon
  split
  · exact s.order.first_congr _ (e _) w hw
  · exact s.order.dealt_congr _ (s.order.first_congr _ (e _)) (e _) w hw
theorem at_of_lt (x : Planes) (k : Fin 64) (i : Fin 1536) {w : ℕ} (h : w < 256) : x.at k i w = x k i ⟨w, h⟩ := dif_pos h
/-- The shares of round `m` read the wires up to round `m` and the openings before it. -/
theorem shares_of_round {x : Place} {h h' : Fin 64 → Fin 1536 → List Bit} {r : Fin 64 → Fin 1536 → ℕ} {e e' : Planes}
    (hh : ∀ k i w, s.C.round w ≤ m → (h k i).getD w 0 = (h' k i).getD w 0)
    (he : ∀ k i (j : Fin 256) o, s.C.opens[(j : ℕ)]? = some o → o.round < m → e k i j = e' k i j) :
    sharesAt s x m h r e = sharesAt s x m h' r e' := by
  funext k i j
  unfold sharesAt
  split
  · next c =>
    obtain ⟨o, a, rfl⟩ := Circuit.opensIn_iff.1 c.2
    obtain ⟨-, -, t, g, -⟩ := s.order.opens a
    rw [a]
    refine Circuit.share_congr (Circuit.before_congr fun j' o' a' b => ?_) (fun v hv => hh _ _ _ (t v hv).le)
      (hh _ _ _ (Circuit.round_of g).le)
    have lt : j' < 256 := (List.getElem?_eq_some_iff.1 a').1.trans_le s.order.opens_le
    rw [at_of_lt _ _ _ lt, at_of_lt _ _ _ lt]
    exact he k i ⟨j', lt⟩ o' a' b
  · rfl
/-- The pieces that `J` does not lack are those of the simulator. -/
theorem Ok.index_blank (hX : X.Ok) {j : Party} (h : j ≠ X.J) : pieceIndex X.A s l X.F j = pieceIndex X.A s l (blank X.J X.n) j := by
  funext k i
  simp only [pieceIndex, blank, update_of_ne h, hX.nonce _ _ _ h, hX.attempt _ _ _ _ h]

/-! ## The clause of the match at one view -/
variable (X)
/-- The links between the evaluators carried `msg` in the rounds before `n`. -/
def Crossed (T : Table P) (s : Sess) (views : ℕ → B64) (slots : ℕ → Slots) (n : ℕ) (msg : Msgs P) : Prop :=
  ∀ m ∈ Ico 1 n, Wired X.held T s views slots m 1 2 (msg m 1 2) ∧ Wired X.held T s views slots m 2 1 (msg m 2 1)
/-- The values that these messages open. -/
def openedBy (n : ℕ) (msg : Msgs P) : Planes := ∑ m ∈ Ico 1 n, ((msg m 1 2).1 + (msg m 2 1).1)
/-- The clause of `Match` at view `n` of a history. -/
def Matched (T : Table P) (S S' : B64 → Option Planes) (s : Sess) (l : Dig) (views : ℕ → B64) (slots : ℕ → Slots) (n : ℕ) (y : Place) :
    Prop :=
  (∀ m ≤ n, S (views m) ≠ none) ∧
  (y = 2 → ∀ k i w, s.Uses k i → s.C.round w ≤ n →
    (X.canon X.F S s l views n 2 k i).getD w 0 = (X.canon (blank X.J X.n) S' s l views n 2 k i).getD w 0) ∧
  ∀ msg : Msgs P, X.Crossed T s views slots n msg → ∀ m ∈ Icc 1 n,
    sharesAt s (across y) m (X.canon X.F S s l views n (across y)) (X.r X.F s l) (openedBy n msg) =
      sharesAt s (across y) m (X.canon (blank X.J X.n) S' s l views n (across y)) (X.r X.F s l) (openedBy n msg)
variable {X}
theorem Crossed.congr (c : X.Crossed T s views slots n msg) (v : ∀ m < n, views m = views₂ m) (e : ∀ m < n, slots m = slots₂ m) :
    X.Crossed T s views₂ slots₂ n msg := fun m hm => by
  have := c m hm
  unfold Wired at this ⊢
  rwa [← v m (mem_Ico.1 hm).2, ← e m (mem_Ico.1 hm).2]
theorem Crossed.unique (i : Inj T) (c : X.Crossed T s views slots n msg) (c' : X.Crossed T s views slots n msg') :
    openedBy n msg = openedBy n msg' := sum_congr rfl fun m hm => by
  rw [(c m hm).1.unique i (c' m hm).1 rfl rfl, (c m hm).2.unique i (c' m hm).2 rfl rfl]
/-- The messages of the last round open no value of an earlier round. -/
theorem Crossed.last (c : X.Crossed T s views slots (n + 1) msg) (h : 1 ≤ n) (hn : n ≤ s.C.E) (k : Fin 64) (i : Fin 1536) (j : Fin 256)
    {o : Opening} (a : s.C.opens[(j : ℕ)]? = some o) (b : o.round < n) : openedBy (n + 1) msg k i j = openedBy n msg k i j := by
  obtain ⟨⟨_, _, _, -, -, e₁⟩, _, _, _, -, -, e₂⟩ := c n (mem_Ico.2 ⟨h, n.lt_succ_self⟩)
  have no : ¬ s.C.opensIn n j := fun c => by
    obtain ⟨o', a', b'⟩ := Circuit.opensIn_iff.1 c
    rw [a] at a'; cases a'; omega
  have ne : n ≠ s.C.E + 3 := by omega
  rw [openedBy, sum_Ico_succ_top h, e₁, e₂]
  simp [shape, no, ne, openedBy]
theorem Matched.congr (h : X.Matched T S S' s l views slots n y) (v : ∀ m ≤ n, views m = views₂ m) (e : ∀ m < n, slots m = slots₂ m)
    (a : ∀ m ≤ n, S (views m) = S₂ (views m)) (a' : ∀ m ≤ n, S' (views m) = S₂' (views m)) :
    X.Matched T S₂ S₂' s l views₂ slots₂ n y := by
  unfold Matched
  rw [← canon_of_strm (S := S) (views := views) fun j m hm => strm_of_eq (v m hm ▸ a m hm) (v m hm),
    ← canon_of_strm (S := S') (views := views) fun j m hm => strm_of_eq (v m hm ▸ a' m hm) (v m hm)]
  exact ⟨fun m hm => v m hm ▸ a m hm ▸ h.1 m hm, h.2.1, fun msg c =>
    h.2.2 msg (c.congr (fun m hm => (v m hm.le).symm) fun m hm => (e m hm).symm)⟩

/-! ## The bits that `J` sees -/
variable (X) in
/-- The bits that `J` in place `y` sees in round `n`, on the stream `u` of the round and the opened values `e`. -/
def seenBy (F : Pieces) (S : B64 → Option Planes) (s : Sess) (l : Dig) (views : ℕ → B64) (n : ℕ) (y : Place) (e u : Planes) : Planes :=
  fun k i w => let h := X.canon F (update S (views n) (some u)) s l views n
    s.C.seen n (y = 2) (Ops.one (across y)) (h (across y) k i) (h 2 k i) (X.r X.F s l k i) (e.at k i) (u.at k i) w
theorem upTo_new (u : Planes) : upTo n (X.strm (update S (views n) (some u)) X.J views) n = u := by simp [upTo, strm]
theorem upTo_old (d : ∀ m < n, views m ≠ views n) (u u' : Planes) (h : m ≠ n) :
    upTo n (X.strm (update S (views n) (some u)) X.J views) m = upTo n (X.strm (update S (views n) (some u')) X.J views) m := by
  unfold upTo
  split
  · next c => exact strm_of_eq (by rw [update_of_ne (d m (c.lt_of_ne h)), update_of_ne (d m (c.lt_of_ne h))]) rfl
  · rfl
theorem seenBy_injective (v : s.S.Distinct) (hy : y ≠ 0) (hJ : s.party y = X.J) (d : ∀ m < n, views m ≠ views n) (e : Planes) :
    Injective (X.seenBy F S s l views n y e) := by
  intro u u' h
  funext k i w
  have h (w : ℕ) (hw : w < 256) := congrFun (congrFun (congrFun h k) i) ⟨w, hw⟩
  rw [← at_of_lt u k i w.2, ← at_of_lt u' k i w.2]
  rcases place_cases hy with rfl | rfl
  · have e₁ : s.S.E₁ = X.J := hJ
    have := h w w.2
    simp only [seenBy, canon, across, dealt₂, half₁, if_pos, (by decide : (2 : Place) ≠ 1), if_false, e₁,
      strm_of_ne (S := update S _ _) (S₂ := S) (e₁ ▸ v.2.2.symm : s.S.E₂ ≠ X.J)] at this
    exact s.order.seen_second this (by decide) (fun m hm => by rw [upTo_old d u u' hm]) (by rw [upTo_new]) (by rw [upTo_new])
  · have e₂ : s.S.E₂ = X.J := hJ
    simp only [seenBy, canon, across, dealt₂, half₁, if_pos, (by decide : (2 : Place) ≠ 1), if_false, e₂,
      strm_of_ne (S := update S _ _) (S₂ := S) (e₂ ▸ v.2.2 : s.S.E₁ ≠ X.J)] at h
    exact s.order.seen_first h (fun m hm => by rw [upTo_old d u u' hm]) (by rw [upTo_new]) (by rw [upTo_new]) w w.2

/-! ## A new stream -/
theorem place_of_party (v : s.S.Distinct) {x : Place} (hx : x ≠ 0) (hy : y ≠ 0) (e : s.party x = s.party y) : x = y := by
  rcases place_cases hx with rfl | rfl <;> rcases place_cases hy with rfl | rfl
  exacts [rfl, absurd e v.2.2, absurd e.symm v.2.2, rfl]
/-- Equal seen bits extend the match from the round before to round `n`. -/
theorem Matched.step (hX : X.Ok) (v : s.S.Distinct) (hJ : s.party y = X.J) (hn : n ≤ s.C.E + 1)
    (d : ∀ m < n, views m ≠ views n) {e u u' : Planes} (he : ∀ msg, X.Crossed T s views slots n msg → openedBy n msg = e)
    (old : ∀ m, n = m + 1 → X.Matched T S S' s l views slots m y)
    (k : X.seenBy X.F S s l views n y e u = X.seenBy (blank X.J X.n) S' s l views n y e u') :
    X.Matched T (update S (views n) (some u)) (update S' (views n) (some u')) s l views slots n y := by
  have k (a : Fin 64) (i : Fin 1536) (w : ℕ) (hw : w < 256) := congrFun (congrFun (congrFun k a) i) ⟨w, hw⟩
  have old (m : ℕ) (h : n = m + 1) : X.Matched T (update S (views n) (some u)) (update S' (views n) (some u')) s l views slots m y :=
    (old m h).congr (fun _ _ => rfl) (fun _ _ => rfl) (fun m' a => (update_of_ne (d m' (by omega)) ..).symm)
      fun m' a => (update_of_ne (d m' (by omega)) ..).symm
  simp only [seenBy] at k
  generalize hS : update S (views n) (some u) = S₁ at *
  generalize update S' (views n) (some u') = S₁' at *
  refine ⟨fun m hm => ?_, fun h a i w us => ?_, fun msg c m hm => ?_⟩
  · rcases hm.eq_or_lt with rfl | hm
    · simp [← hS]
    · exact (old (n - 1) (by omega)).1 m (by omega)
  · subst h
    have e₁ : s.S.E₁ ≠ X.J := fun c => v.2.2 (c.trans hJ.symm)
    have b (F S) : X.canon F S s l views n 2 a i = s.C.dealt (X.canon F S s l views n 1 a i) (pieceIndex X.A s l F s.S.E₁ a i)
      fun m => (upTo n (X.strm S s.S.E₁ views) m).at a i := rfl
    rw [b, b, ← hX.index_blank e₁, strm_of_ne (S := S₁') (S₂ := S₁) e₁]
    refine s.order.dealt_of_dealt _ _ (fun m hm w dw => ?_) w
    rw [← b, strm_of_ne (S := S₁) (S₂ := S₁') e₁, hX.index_blank e₁, ← b]
    obtain ⟨_, _, _, g⟩ := Circuit.dealtIn_iff.1 dw
    rcases hm.eq_or_lt with rfl | hm
    · have := k a i w ((Circuit.lt_of_gate g).trans_le s.order.gates_le)
      rwa [Circuit.seen_dealt rfl dw, Circuit.seen_dealt rfl dw] at this
    · have r : s.C.round w ≤ n - 1 := by rw [Circuit.round_of g]; omega
      rw [canon_of_le (Nat.sub_le n 1) _ _ _ _ r, canon_of_le (Nat.sub_le n 1) _ _ _ _ r]
      exact (old (n - 1) (by omega)).2.1 rfl a i w us r
  · rcases (mem_Icc.1 hm).2.eq_or_lt with rfl | lt
    · funext a i j
      unfold sharesAt
      split
      · next c' =>
        obtain ⟨o, g, rfl⟩ := Circuit.opensIn_iff.1 c'.2
        have := k a i o.mask ((Circuit.lt_of_gate (s.order.opens g).2.2.2.1).trans_le s.order.gates_le)
        rw [s.order.seen_mask g, s.order.seen_mask g] at this
        rw [g, he msg c]
        exact this
      · rfl
    · obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have h₁ := (mem_Icc.1 hm).1
      have back (F S) : sharesAt s (across y) m (X.canon F S s l views (n + 1) (across y)) (X.r X.F s l) (openedBy (n + 1) msg) =
          sharesAt s (across y) m (X.canon F S s l views n (across y)) (X.r X.F s l) (openedBy n msg) :=
        shares_of_round (fun a i w hw => canon_of_le n.le_succ _ a i w (by omega))
          fun a i j o g b => c.last (by omega) (by omega) a i j g (by omega)
      rw [back, back]
      exact (old n rfl).2.2 msg (fun m' hm' => c m' (Ico_subset_Ico_right n.le_succ hm')) m (mem_Icc.2 ⟨h₁, by omega⟩)
/-- **A bijection of a new stream keeps the match.** -/
theorem Match.fresh (hX : X.Ok) (i : Inj T) (M : X.Match T S S') (v : s.Valid) (b : s.blank = s) (H : Hist T s l views slots n)
    (hn : n ≤ s.C.E + 1) (hy : y ≠ 0) (hJ : s.party y = X.J) (drawn : ∀ m < n, S (views m) ≠ none) (new : S (views n) = none) :
    ∃ φ : Planes ≃ Planes, ∀ u, X.Match T (update S (views n) (some u)) (update S' (views n) (some (φ u))) := by
  have d : ∀ m < n, views m ≠ views n := fun m hm e => drawn m hm (e ▸ new)
  let e : Planes := if c : ∃ msg, X.Crossed T s views slots n msg then openedBy n c.choose else 0
  have he (msg : Msgs P) (c : X.Crossed T s views slots n msg) : openedBy n msg = e := by
    have c' : ∃ msg, X.Crossed T s views slots n msg := ⟨msg, c⟩
    simp only [e, dif_pos c']
    exact c.unique i c'.choose_spec
  let ψ (F : Pieces) (S : B64 → Option Planes) : Planes ≃ Planes :=
    Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (seenBy_injective (X := X) (F := F) (S := S) (l := l) v.1 hy hJ d e))
  refine ⟨(ψ X.F S).trans (ψ (blank X.J X.n) S').symm, fun u => ⟨fun V => ?_, fun V h => ?_, ?_⟩⟩
  · by_cases c : V = views n
    · simp [c]
    · rw [update_of_ne c, update_of_ne c, M.dom]
  · by_cases c : V = views n
    · exact c ▸ H.view_mem le_rfl
    · exact M.named V (by rwa [update_of_ne c] at h)
  · intro s₂ l₂ views₂ slots₂ n₂ y₂ v₂ b₂ hn₂ hy₂ hJ₂ H₂ k
    show X.Matched T _ _ s₂ l₂ views₂ slots₂ n₂ y₂
    by_cases c : views₂ n₂ = views n
    · obtain ⟨rfl, rfl, rfl, ev, es⟩ := H.unique_blank i b b₂ H₂ c.symm
      obtain rfl := place_of_party v.1 hy hy₂ (hJ.trans hJ₂.symm)
      refine (Matched.step hX v.1 hJ hn d he (fun m hm => ?_) ((ψ (blank X.J X.n) S').apply_symm_apply (ψ X.F S u)).symm).congr ev es
        (fun _ _ => rfl) fun _ _ => rfl
      exact M.same s l views slots m y v b (by omega) hy hJ (H.take (by omega)) (drawn m (by omega))
    · rw [update_of_ne c] at k
      have m : X.Matched T S S' s₂ l₂ views₂ slots₂ n₂ y₂ := M.same s₂ l₂ views₂ slots₂ n₂ y₂ v₂ b₂ hn₂ hy₂ hJ₂ H₂ k
      have ne : ∀ m' ≤ n₂, views₂ m' ≠ views n := fun m' a e => m.1 m' a (e ▸ new)
      exact m.congr (fun _ _ => rfl) (fun _ _ => rfl) (fun m' a => (update_of_ne (ne m' a) ..).symm)
        fun m' a => (update_of_ne (ne m' a) ..).symm
end Stateless.Steps.Ops.Fix
