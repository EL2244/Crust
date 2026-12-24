import MoulinProg.KDealF
/-! Contract: the message of round 2. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

section
variable {N : Nat} {pos L : Nat → Nat} {X : Nat → Nat → Nat} {T : Nat → Nat → Bytes} {S : Nat → Nat → Prop}
def KPost (N : Nat) (L : Nat) (X : Nat → Nat) (T : Nat → Bytes) (S : Nat → Prop) (a b : Vec) : Prop := b.size = a.size ∧ Bnd b 256 ∧
  (∀ k, k < N → S k → Has b (X k) (T k)) ∧ ∀ n, (∀ k, k < N → S k → n < X k ∨ X k + L ≤ n) → rd b n = rd a n
theorem kChain (hT : ∀ c k, (S c k → (T c k).length = L c) ∧ (¬ S c k → T c k = []))
    (A : ∀ c k, c < 4 → k < N → pos k ≤ X c k ∧ X c k + (T c k).length ≤ pos (k + 1))
    (B : ∀ c c' k, c < c' → c' < 4 → k < N → X c k + (T c k).length ≤ X c' k) (M : ∀ k k', k ≤ k' → pos k ≤ pos k')
    {a0 a1 a2 a3 a4 : Vec} (hs : pos N ≤ a0.size) (p0 : KPost N (L 0) (X 0) (T 0) (S 0) a0 a1) (p1 : KPost N (L 1) (X 1) (T 1) (S 1) a1 a2)
    (p2 : KPost N (L 2) (X 2) (T 2) (S 2) a2 a3) (p3 : KPost N (L 3) (X 3) (T 3) (S 3) a3 a4) :
    (∀ c k, c < 4 → k < N → Has a4 (X c k) (T c k)) ∧ (∀ n, n < pos 0 → rd a4 n = rd a0 n) ∧ a4.size = a0.size := by
  have keep : ∀ {c c' k a b}, c < c' → c' < 4 → k < N → KPost N (L c') (X c') (T c') (S c') a b → Has a (X c k) (T c k) → Has b (X c k) (T c k) :=
    fun {c c' k a b} h1 h2 hk p h => h.keep p.1 fun n u v => p.2.2.2 n fun k' hk' s => by
      have e := (hT c' k').1 s; have x := A c k (by omega) hk; have y := A c' k' h2 hk'
      rcases Nat.lt_trichotomy k k' with z | z | z
      · have := M (k + 1) k' z; omega
      · subst z; have := B c c' k h1 h2 hk; omega
      · have := M (k' + 1) k z; omega
  have low : ∀ {c a b n}, c < 4 → n < pos 0 → KPost N (L c) (X c) (T c) (S c) a b → rd b n = rd a n := fun {c a b n} h hn p =>
    p.2.2.2 n fun k hk _ => by have := A c k h hk; have := M 0 k (by omega); omega
  have sz : a4.size = a0.size := p3.1.trans (p2.1.trans (p1.1.trans p0.1))
  refine ⟨fun c k hc hk => ?_, fun n hn => by rw [low (by omega) hn p3, low (by omega) hn p2, low (by omega) hn p1, low (by omega) hn p0], sz⟩
  by_cases s : S c k
  · obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    · exact keep (by omega) (by omega) hk p3 (keep (by omega) (by omega) hk p2 (keep (by omega) (by omega) hk p1 (p0.2.2.1 k hk s)))
    · exact keep (by omega) (by omega) hk p3 (keep (by omega) (by omega) hk p2 (p1.2.2.1 k hk s))
    · exact keep (by omega) (by omega) hk p3 (p2.2.2.1 k hk s)
    · exact p3.2.2.1 k hk s
  · have := A c k hc hk; have := M (k + 1) N hk
    rw [(hT c k).2 s] at *
    exact ⟨by simp at *; omega, by simp [cut]⟩
end
theorem kSend {R : Par} (up : ¬ R.pk) (ok : R.Ok) (v : View) (key : E2E.Vec) (i : Place) : (R.send v key i []).ent = .nil ∧
    encM (R.send v key i [], []) = ids.flatMap fun j => body ((R.dealMsg v i).plain j) ++ body ((R.dealMsg v i).kept j) := by
  unfold Par.send
  by_cases k : R.kind = .reshare
  · rw [if_pos k]
    by_cases hi : i ∈ R.S
    · have : R.sendR v key i [] = R.dealMsg v i := by simp [Par.sendR, hi]
      rw [this]; exact ⟨rfl, by simp [encM, Par.dealMsg, body, encP, encQ, E2E.Vec.nil]⟩
    · have : R.sendR v key i [] = {} := by simp [Par.sendR, hi]
      have hD : i ∉ R.D := by rw [Par.D, if_pos k]; exact hi
      rw [this]
      refine ⟨rfl, ?_⟩
      have e : ∀ kept j, ¬ R.Sends kept i j := fun _ _ h => hD h.1
      simp [encM, Par.dealMsg, Par.piece, e, body, encP, encQ, E2E.Vec.nil]
  · rw [if_neg k, if_neg up]
    have : R.sendKB v i [] = R.dealMsg v i := by simp [Par.sendKB]
    rw [this]; exact ⟨rfl, by simp [encM, Par.dealMsg, body, encP, encQ, E2E.Vec.nil]⟩
section
variable {R : Par} {i : Place} {o : Ops} {rid : Y} {v : View} {key : E2E.Vec} {hd px sx ks : Vec} (hO : Tied O o) (up : ¬ R.pk)
  (hh : HdrK R i hd px sx) (hk : Keys o R i rid v.s key hd ks)
include hO up hh hk
theorem firstK_spec {res : Vec} (h1 : res.size = 4) (h2 : rd res 0 ≤ 40000) :
    j_firstK.Does O [] [px, sx, res, hd, ks] fun _ out => out 0 = px ∧ Only sx (out 1) [(word hd 288, sx.size)] ∧
      Wrote (R.send v key i []) [] (rd res 0) (mxK R) hd (out 1) (out 2) := by
  have ok := hh.ok; have hp := hh.toParams
  have G := geo up ok; have ln := G.len; have cn := counts up ok; have pl := places_small up ok hp
  have sz := hp.size; have bh := hp.bnd; obtain ⟨p1, p2⟩ := hp.pos
  obtain ⟨-, w1, w2, w3⟩ := hh.eng
  have bsx := hh.bsx
  have pe := kPos_le (i := i) up ok (word hd 288 + rd res 0 + 64)
  have w : 2 ≤ R.wd := by omega
  have a1 := ndeal_le (c := R.cntP false) w; have a2 := ndeal_le (c := R.cntP true) w
  have a3 := ndeal_le (c := R.cntQ false) w; have a4 := ndeal_le (c := R.cntQ true) w
  have lP : Lanes o R i ks v.s.p := fun j hj l hl => hk.srcP hj hl
  have lQ : Lanes o R i ks v.s.q := fun j hj l hl => hk.srcQ hj hl
  obtain ⟨m1, m2⟩ := kSend up ok v key i
  rw [kIds G.sorted fun j hj => by
    have e : ∀ kept, ¬ R.Sends kept i j := fun kept h => hj (G.recv_sub kept h.2.1)
    simp [Par.dealMsg, Par.piece, e, body, encP, encQ]] at m2
  vc_start
  vc_step 1
  have ew : load64_r = word hd 288 := by rw [h_load64.1, le_slice_zero (Nat.le_refl _)]; rfl
  vc_step 1
  have es : s = word hd 288 + rd res 0 := by omega
  rw [← es] at pe
  vc_call (fun (d : Vec) (hd' : d.size = 18) => offK_spec O up ok hp hd')
  vc_call (fun (g : Vec) (hg : g.size = 7) => (show j_kgeo.Does O [0] [g, hd] fun _ out => IsGeo R false (out 0) from kgeo_spec O up ok hp hg false))
  vc_call (fun (g : Vec) (hg : g.size = 7) => (show j_kgeo.Does O [1] [g, hd] fun _ out => IsGeo R true (out 0) from kgeo_spec O up ok hp hg true))
  vc_call (fun (off : Vec) (h : off.size = 1024) => dealOff_spec O up ok hp h h_j_kgeo_0 h_j_kgeo h_j_offK (o := s + 64) (by omega))
  obtain ⟨-, ee, hx⟩ := h_j_dealOff
  obtain ⟨ds, -, -, -, -, -, -, -, -, -, -, -, -, d12, d13, d14, d15, -⟩ := h_j_offK.all
  have g00 := h_j_kgeo_0.get
  generalize eT : (fun c k : Nat => let x := R.dealMsg v i; let j := R.places[k]!
    if c = 0 then encZ (x.plain j).p else if c = 1 then encZ (x.plain j).q else if c = 2 then encZ (x.kept j).p else encZ (x.kept j).q) = T
  generalize eS : (fun c k : Nat => R.Sends (decide (2 ≤ c)) i R.places[k]!) = S
  generalize eL : (fun c : Nat => if c = 0 then kLP R false else if c = 1 then kLQ R false else if c = 2 then kLP R true else kLQ R true) = L
  have hT : ∀ c k, (S c k → (T c k).length = L c) ∧ (¬ S c k → T c k = []) := fun c k => by
    subst eT eS eL
    dsimp only
    generalize R.places[k]! = j
    have z : ∀ {p : Nat} [FermatPrime p], encZ ([] : List (Zp p)) = [] := rfl
    by_cases c0 : c = 0
    · subst c0; exact ⟨fun h => by simp [Par.dealMsg, Par.piece, show R.Sends false _ _ from h, length_encZ, kTab_len, lenZ_P, kLP],
        fun h => by simp [Par.dealMsg, Par.piece, show ¬ R.Sends false _ _ from h, z]⟩
    by_cases c1 : c = 1
    · subst c1; exact ⟨fun h => by simp [Par.dealMsg, Par.piece, show R.Sends false _ _ from h, length_encZ, kTab_len, lenZ_Q, kLQ],
        fun h => by simp [Par.dealMsg, Par.piece, show ¬ R.Sends false _ _ from h, z]⟩
    have t : decide (2 ≤ c) = true := decide_eq_true (by omega)
    simp only [t, c0, c1, if_false]
    by_cases c2 : c = 2
    · exact ⟨fun h => by simp [c2, Par.dealMsg, Par.piece, h, length_encZ, kTab_len, lenZ_P, kLP], fun h => by simp [c2, Par.dealMsg, Par.piece, h, z]⟩
    · exact ⟨fun h => by simp [c2, Par.dealMsg, Par.piece, h, length_encZ, kTab_len, lenZ_Q, kLQ], fun h => by simp [c2, Par.dealMsg, Par.piece, h, z]⟩
  have hl : ∀ k, (T 0 k).length = kBit R i false k * kLP R false ∧ (T 1 k).length = kBit R i false k * kLQ R false ∧
      (T 2 k).length = kBit R i true k * kLP R true ∧ (T 3 k).length = kBit R i true k * kLQ R true := fun k => by
    have q : ∀ c b, S c k = R.Sends b i R.places[k]! → (T c k).length = kBit R i b k * L c := fun c b h => by
      unfold kBit; by_cases y : S c k
      · rw [(hT c k).1 y, bit_pos (h ▸ y), Nat.one_mul]
      · rw [(hT c k).2 y, bit_neg (h ▸ y), Nat.zero_mul]; rfl
    subst eS eL
    exact ⟨q 0 false rfl, q 1 false rfl, q 2 true rfl, q 3 true rfl⟩
  have ps := kPos_succ R i (s + 64)
  have A : ∀ c k, c < 4 → k < R.places.length → kPos R i (s + 64) k ≤ rd off (4 * k + c) ∧ rd off (4 * k + c) + (T c k).length ≤ kPos R i (s + 64) (k + 1) :=
    fun c k hc h => by
      have := hx k h; have := hl k; have := ps k; have : rd off (4 * k + 0) = rd off (4 * k) := rfl
      obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
      all_goals omega
  have B : ∀ c c' k, c < c' → c' < 4 → k < R.places.length → rd off (4 * k + c) + (T c k).length ≤ rd off (4 * k + c') := fun c c' k h1 h2 h => by
    have := hx k h; have := hl k
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      (c = 0 ∧ c' = 1) ∨ (c = 0 ∧ c' = 2) ∨ (c = 0 ∧ c' = 3) ∨ (c = 1 ∧ c' = 2) ∨ (c = 1 ∧ c' = 3) ∨ (c = 2 ∧ c' = 3) := by omega
    all_goals (try rw [Nat.add_zero]); omega
  have M : ∀ k k', k ≤ k' → kPos R i (s + 64) k ≤ kPos R i (s + 64) k' := fun _ _ => kPos_mono R i _
  have p0 : kPos R i (s + 64) 0 = s + 64 := rfl
  have r1 : ∀ c k, c < 4 → k < R.places.length → S c k → rd off (4 * k + c) + L c ≤ sx.size := fun c k hc h y => by
    have := A c k hc h; have := (hT c k).1 y; have := M (k + 1) _ h; omega
  have r2 : ∀ c k k', c < 4 → k < k' → k' < R.places.length → S c k → rd off (4 * k + c) + L c ≤ rd off (4 * k' + c) := fun c k k' hc h h' y => by
    have := A c k hc (by omega); have := A c k' hc h'; have := (hT c k).1 y; have := M (k + 1) _ h; omega
  have fin : ∀ a0 a : Vec, a0 = splice sx s (zeros 64) → a.size = sx.size → Bnd a 256 → (∀ c k, c < 4 → k < R.places.length → Has a (rd off (4 * k + c)) (T c k)) →
      (∀ n, n < s + 64 → rd a n = rd a0 n) → Only sx a [(word hd 288, sx.size)] ∧
      Wrote (R.send v key i []) [] (rd res 0) (mxK R) hd a (wr (wr (wr res 1 (e - s)) 2 0) 3 0) := fun _ a a0 a1 a2 a3 a4 => by
    rw [a0] at a4
    obtain ⟨c1, c2⟩ := kCat (a := a) (pos := kPos R i (s + 64)) (n := R.places.length) (T := fun k => (T 0 k ++ T 1 k) ++ (T 2 k ++ T 3 k))
      (by have := M 0 _ (Nat.zero_le R.places.length); omega) (fun k _ => by have := ps k; have := hl k; simp only [List.length_append]; omega)
      fun k h => by
        obtain ⟨x0, x1, x2, x3⟩ := hx k h; obtain ⟨l0, l1, l2, -⟩ := hl k
        rw [Has.append, Has.append, Has.append, List.length_append, ← Nat.add_assoc, l0, l1, l2, ← x3, ← x2, ← x1, ← x0]
        exact ⟨⟨a3 0 k (by omega) h, a3 1 k (by omega) h⟩, a3 2 k (by omega) h, a3 3 k (by omega) h⟩
    have e3 : encM (R.send v key i [], []) = (List.range R.places.length).flatMap fun k => (T 0 k ++ T 1 k) ++ (T 2 k ++ T 3 k) := by
      rw [m2, ← eT]; simp only [body, encZ_P, encZ_Q]; rfl
    have e4 : plain (R.send v key i [], []) [] = List.replicate 64 0 ++ encM (R.send v key i [], []) := by simp [plain]
    rw [← e3, p0] at c1 c2
    refine ⟨⟨a1, a2, fun n hn => ?_⟩, ?_, ?_, ?_, ?_⟩
    · rcases hn _ (List.mem_singleton.2 rfl) with y | y
      · rw [a4 n (by omega), rd_splice_out (by omega)]
      · rw [rd_of_le (by omega), rd_of_le y]
    · rw [e4, Has.append, ← es, List.length_replicate]
      refine ⟨Has.keep (a := splice sx s (zeros 64)) (toList_zeros ▸ Has.splice (by simp; omega)) (by simp [a1]) fun k _ y => a4 k (by simpa using y), c1⟩
    · rw [m1]; exact ⟨⟨Nat.zero_le _, rfl⟩, Nat.zero_le _⟩
    · rw [e4, m1]; simp [rd_wr, h1, E2E.Vec.nil]; omega
    · rw [e4]; simp; omega
  have se : s ≤ e := by have := M 0 _ (Nat.zero_le R.places.length); omega
  have e48 : (slice sx s 64).size = 64 := size_slice (by omega)
  have b0 : ∀ n, Bnd (splice sx s (zeros n)) 256 := fun _ => bsx.splice (Bnd.zeros (by decide))
  vc
  vc_split
  · have hi : i ∈ R.D := pl.2.2.2.2.2.2.1.2 (by omega)
    have k0 : ∀ m : Vec, m.size = sx.size → Bnd m 256 → j_dealOut.Does O [0, 0, rd d 12, 16291530649] [m, off, hd, ks, g0] fun _ out =>
        KPost R.places.length (L 0) (fun k => rd off (4 * k + 0)) (T 0) (S 0) m (out 0) := fun m u1 u2 => by
      subst eT eS eL; rw [d12]
      exact (dealOut_spec O up ok hp Md.P hO hk.size hk.bnd lP h_j_kgeo_0 (c := 0) (cnt := R.cntP false) hi u2 (by omega) sz_off (by omega) (by omega)
        (fun k a b => by rw [u1, lenZ_P]; exact r1 0 k (by omega) a b) fun k k' a b c _ => by rw [lenZ_P]; exact r2 0 k k' (by omega) a b c).mono
        fun _ _ h => by rw [lenZ_P] at h; exact h
    have k1 : ∀ m : Vec, m.size = sx.size → Bnd m 256 → j_dealOut.Does O [0, 1, rd d 14, 8380417] [m, off, hd, ks, g0] fun _ out =>
        KPost R.places.length (L 1) (fun k => rd off (4 * k + 1)) (T 1) (S 1) m (out 0) := fun m u1 u2 => by
      subst eT eS eL; rw [d14]
      exact (dealOut_spec O up ok hp Md.q hO hk.size hk.bnd lQ h_j_kgeo_0 (c := 1) (cnt := R.cntQ false) hi u2 (by omega) sz_off (by omega) (by omega)
        (fun k a b => by rw [u1, lenZ_Q]; exact r1 1 k (by omega) a b) fun k k' a b c _ => by rw [lenZ_Q]; exact r2 1 k k' (by omega) a b c).mono
        fun _ _ h => by rw [lenZ_Q] at h; exact h
    have k2 : ∀ m : Vec, m.size = sx.size → Bnd m 256 → j_dealOut.Does O [1, 2, rd d 13, 16291530649] [m, off, hd, ks, g1] fun _ out =>
        KPost R.places.length (L 2) (fun k => rd off (4 * k + 2)) (T 2) (S 2) m (out 0) := fun m u1 u2 => by
      subst eT eS eL; rw [d13]
      exact (dealOut_spec O up ok hp Md.P hO hk.size hk.bnd lP h_j_kgeo (c := 2) (cnt := R.cntP true) hi u2 (by omega) sz_off (by omega) (by omega)
        (fun k a b => by rw [u1, lenZ_P]; exact r1 2 k (by omega) a b) fun k k' a b c _ => by rw [lenZ_P]; exact r2 2 k k' (by omega) a b c).mono
        fun _ _ h => by rw [lenZ_P] at h; exact h
    have k3 : ∀ m : Vec, m.size = sx.size → Bnd m 256 → j_dealOut.Does O [1, 3, rd d 15, 8380417] [m, off, hd, ks, g1] fun _ out =>
        KPost R.places.length (L 3) (fun k => rd off (4 * k + 3)) (T 3) (S 3) m (out 0) := fun m u1 u2 => by
      subst eT eS eL; rw [d15]
      exact (dealOut_spec O up ok hp Md.q hO hk.size hk.bnd lQ h_j_kgeo (c := 3) (cnt := R.cntQ true) hi u2 (by omega) sz_off (by omega) (by omega)
        (fun k a b => by rw [u1, lenZ_Q]; exact r1 3 k (by omega) a b) fun k k' a b c _ => by rw [lenZ_Q]; exact r2 3 k k' (by omega) a b c).mono
        fun _ _ h => by rw [lenZ_Q] at h; exact h
    vc_call (k0 _ size_splice (b0 _))
    have q0 := h_j_dealOut
    vc_call (k1 _ (q0.1.trans size_splice) q0.2.1)
    have q1 := h_j_dealOut
    vc_call (k2 _ (q1.1.trans (q0.1.trans size_splice)) q1.2.1)
    have q2 := h_j_dealOut
    vc_call (k3 _ (q2.1.trans (q1.1.trans (q0.1.trans size_splice))) q2.2.1)
    have q3 := h_j_dealOut
    vc
    obtain ⟨c1, c2, c3⟩ := kChain (X := fun c k => rd off (4 * k + c)) hT A B M (by rw [size_splice]; omega) q0 q1 q2 q3
    exact ⟨rfl, fin _ _ (by rw [e48]) (c3.trans size_splice) q3.2.1 c1 c2⟩
  · vc
    have hi : i ∉ R.D := fun h => hc (by have := pl.2.2.2.2.2.2.1.1 h; omega)
    refine ⟨rfl, fin _ _ (by rw [e48]) size_splice (b0 _) (fun c k a b => ?_) fun _ _ => rfl⟩
    have x := A c k a b; have := M (k + 1) _ b
    rw [(hT c k).2 (by rw [← eS]; exact fun h => hi h.1)] at x ⊢
    exact ⟨by rw [size_splice]; omega, by simp [cut]⟩
end
end Threshold.JPf
