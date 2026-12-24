import Flurry.Witness.FullRules
import Flurry.Witness.Join
/-! # The hand-overs and the session along one path -/
noncomputable section
open Common
namespace Flurry.Wit.Full
open Classical Finset Function Setup Strong
variable {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey}
  {g : (z : Bytes ⊕ GIn G) → Low G z} {e : Roles G} {u : Draws G} {nm : Party G → Party G → PairKey}
  {st : Party G → Party G → Share} {k : Made G} {eS : ℝ}

theorem Serves.D {i room c} (h : Serves k i room c) : c.D = k.r.D := congrArg Vouch.D h.2.2.2.1
theorem Serves.kid {i room c} (h : Serves k i room c) : c.kid = k.r.kid := congrArg Vouch.kid h.2.2.2.1
theorem Serves.room {i room room' c} (h : Serves k i room c) (b : Fin 128 → ℕ) (l : ∀ j, room' ≤ b j) :
    Serves k i room' { c with budget := b } := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, l⟩
theorem gain_self (t : ℕ) (i : Party G) (γ : ℕ) : gain t i {i} (fun _ => γ) = γ := by simp [gain, less]
theorem Base.pair {s : St G} (h : Base nm s) : s.2.pair s.1 = nm := by rw [h.2.1]; exact h.1

theorem handOver_run (J : Core I K g u.a e.D) (ok : e.Ok) (turn : hv g (.turn k.r.kid) = u.turn) (kept : Kept g e u nm st k)
    {s : St G} (h : Keyed e u nm st k s) {P} (hp : ∀ v t, Ready e u nm st k t → t.1.vouched = s.1.vouched → P v t) :
    J.W (handOver e k) s P := by
  obtain ⟨hT, sd, rs, -, hon, aff⟩ := ok
  obtain ⟨⟨hD, ht, -, -⟩, -, kp⟩ := kept
  refine J.toWp.among (fun _ => ()) (fun E t => Base nm t ∧ t.1.vouched = s.1.vouched ∧ t.1.next = #e.D + #E ∧
    (∀ i ∈ e.D, i ∉ E → (∃ c, t.1.keys (place e.D i) = some c ∧ Serves k i e.cost c) ∧ t.2.F (place e.D i) = shareOf e u st i) ∧
    ∀ i ∈ E, (∃ c, t.1.keys (#e.D + place e.R i) = some c ∧ Serves k i e.cost c) ∧ t.2.F (#e.D + place e.R i) = shareOf e u st i)
    ?_ ⟨h.1, rfl, h.2.1, fun i hi _ => ?_, nofun⟩ fun t ⟨b, v, n, old, new⟩ => hp _ t ⟨b, n, fun i hi => ?_⟩ v
  · rintro E hE j hj jE pl ⟨m, z⟩ ⟨b, v, n, old, new⟩
    dsimp only at v n old new
    have jD := sd (rs hj)
    obtain ⟨⟨c, kc, sc⟩, -⟩ := old j jD jE
    have low (i) (hi : i ∈ e.D) (x : ℕ) : place e.D i ≠ #e.D + x := ((place_lt hi).trans_le (Nat.le_add_right ..)).ne
    rw [pl] at n
    refine J.bind (J.does ⟨rfl, jD⟩ (do_enter ⟨hon j jD j le_rfl, hD ▸ jD, hD ▸ hT.trans (card_le_card sd)⟩
      (enters b.pair ?_ fun nu => ?_)))
    · rw [turn]; dsimp only [Flurry.entered]; rw [hD]; exact (kp j jD).2
    rw [turn]
    refine J.bind (J.does trivial (do_give (k := c) ?_ ⟨sc.2.1, sc.2.2.2.2⟩ ?_))
    · dsimp only [Mem.afterEnter]; rw [n, update_of_ne (low j jD _)]; exact kc
    refine J.bind (J.does trivial (do_take (k := { Flurry.entered [] j k.r k.ds (k.v j) with nu := nu }) ?_ rfl (fun i hi => ?_) ?_))
    · dsimp only [Mem.afterEnter, Mem.afterGive]; rw [n, update_of_ne (low j jD _).symm, update_self]
    · obtain rfl := mem_singleton.1 hi
      refine does_take ?_
      dsimp only [Flurry.entered, Mem.afterEnter, Mem.afterGive]
      rw [sc.1, sc.kid, b.2.1]
    refine J.pure ⟨rfl, b, v, ?_, fun i hi iE => ?_, fun i hi => ?_⟩
    · dsimp only [Mem.afterEnter, Mem.afterGive, Mem.afterTake]; rw [n, card_insert_of_notMem jE, pl, add_assoc]
    · have ij : i ≠ j := fun c => iE (c ▸ mem_insert_self ..)
      have := old i hi fun c => iE (mem_insert_of_mem c)
      dsimp only [Mem.afterEnter, Mem.afterGive, Mem.afterTake]
      rwa [n, update_of_ne (low i hi _), update_of_ne (fun c => ij (place_inj hi jD c)), update_of_ne (low i hi _),
        update_of_ne (low i hi _)]
    · dsimp only [Mem.afterEnter, Mem.afterGive, Mem.afterTake]
      rw [n]
      rcases mem_insert.1 hi with rfl | hi
      · rw [update_self, update_self]
        refine ⟨⟨_, rfl, rfl, rfl, ⟨_, rfl⟩, rfl, fun l => ?_⟩, ?_⟩
        · exact (gain_self G.T i e.cost).ge.trans (Nat.le_add_left ..)
        · dsimp only [Flurry.entered]; rw [hD]; exact (kp i jD).1
      · have ne : #e.D + place e.R i ≠ #e.D + place e.R j := fun c =>
          jE (place_inj (hE hi) hj (Nat.add_left_cancel c) ▸ hi)
        rw [update_of_ne ne, update_of_ne (low j jD _).symm, update_of_ne ne, update_of_ne ne]
        exact new i hi
  · obtain ⟨⟨c, kc, -, sc⟩, f⟩ := h.2.2 i hi
    exact ⟨⟨c, kc, sc.1, sc.2.1, sc.2.2.1, sc.2.2.2.1, fun l => aff.trans (sc.2.2.2.2 l)⟩, f⟩
  · rw [Roles.key]
    split_ifs with r
    exacts [new i r, old i (sd hi) r]

/-! ## The session -/
theorem key_inj (ok : e.Ok) : Set.InjOn e.key e.S := by
  intro i hi j hj h
  have li := place_lt (ok.2.1 hi); have lj := place_lt (ok.2.1 hj)
  unfold Roles.key at h
  split_ifs at h with a b b
  · exact place_inj a b (Nat.add_left_cancel h)
  · omega
  · omega
  · exact place_inj (ok.2.1 hi) (ok.2.1 hj) h
theorem token_inj : Set.InjOn e.token e.S := fun _ hi _ hj h => place_inj hi hj (Nat.add_left_cancel h)
variable (g e u k) in
/-- What Commit sends for party i, with the opening 0. -/
def sent (i : Party G) : Dig × Cover := ((hv g (.commit (.token k.r.kid i) 0)).1,
  full (enc (G.row #e.D).b (image u.a.2 (u.y i))) + (hv g (.commit (.token k.r.kid i) 0)).2)
variable (g e u k) in
def tokenOf (i : Party G) (bound : Option (Request G)) : Token G := ⟨e.key i, (sent g e u k i).1, (sent g e u k i).2, bound⟩
theorem commit_loop (J : Core I K g u.a e.D) (pos : Possible e u) (hD : k.r.D = e.D) {s : St G} (h : Ready e u nm st k s) {P}
    (hp : ∀ t, Base nm t → t.1.vouched = s.1.vouched → t.1.keys = s.1.keys → t.2.F = s.2.F →
      (∀ i ∈ e.S, t.1.tokens (e.token i) = some (tokenOf g e u k i none) ∧ t.2.y (e.token i) = modq (u.y i).1) →
      P (fun i => if i ∈ e.S then sent g e u k i else 0) t) :
    J.W (among e.S 0 fun i => ask (.commit (e.key i))) s P := by
  refine J.toWp.among (sent g e u k) (fun E t => Base nm t ∧ t.1.vouched = s.1.vouched ∧ t.1.next = #e.D + #e.R + #E ∧
    t.1.keys = s.1.keys ∧ t.2.F = s.2.F ∧
    ∀ i ∈ E, t.1.tokens (e.token i) = some (tokenOf g e u k i none) ∧ t.2.y (e.token i) = modq (u.y i).1)
    ?_ ⟨h.1, rfl, h.2.1, rfl, rfl, nofun⟩ fun t ⟨b, v, _, ks, f, tk⟩ => hp t b v ks f tk
  rintro E hE j hj jE pl ⟨m, z⟩ ⟨b, v, n, ks, f, tk⟩
  dsimp only at v n ks f tk
  obtain ⟨⟨c, kc, sc⟩, -⟩ := h.2.2 j hj
  have cD : c.D = e.D := sc.D.trans hD
  rw [pl] at n
  refine J.ask trivial (gets_commit (k := c) (x := u.y j) (ks ▸ kc) b.2.2 (by rw [Key.row, cD]; exact pos.2 j hj) ?_)
  dsimp only [Key.row, Key.token]
  rw [cD, sc.1, sc.kid]
  refine ⟨rfl, b, v, ?_, ks, f, fun i hi => ?_⟩
  · dsimp only [Mem.afterCommit]; rw [n, card_insert_of_notMem jE, pl]; rfl
  · dsimp only [Mem.afterCommit]
    rw [show m.next = e.token j from n]
    rcases mem_insert.1 hi with rfl | hi
    · rw [update_self, update_self]; exact ⟨rfl, rfl⟩
    · have ne : e.token i ≠ e.token j := fun c => jE (token_inj (hE hi) hj c ▸ hi)
      rw [update_of_ne ne, update_of_ne ne]; exact tk i hi
theorem reveal_loop (J : Core I K g u.a e.D) (ok : e.Ok) (hD : k.r.D = e.D) {L sum} (hL : ∀ i ∈ e.S, L i = (sent g e u k i).1)
    {s : St G} (b : Base nm s) (ks : ∀ i ∈ e.S, ∃ c, s.1.keys (e.key i) = some c ∧ Serves k i e.cost c)
    (tk : ∀ i ∈ e.S, s.1.tokens (e.token i) = some (tokenOf g e u k i none)) {P}
    (hp : let ct : Request G := ⟨k.r.kid, muAt g k.r.pk e.msg, [], e.S, L, sum⟩
      ∀ m : Mem G, m.named = nm → m.vouched = s.1.vouched → (∀ i ∈ e.S, (∃ c, m.keys (e.key i) = some c ∧ Serves k i 0 c) ∧
        m.tokens (e.token i) = some (tokenOf g e u k i (some ct)) ∧ (i, k.r, e.msg, ct) ∈ m.revealed) → P 0 (m, s.2)) :
    J.W (among e.S 0 fun i => ask (.reveal (e.key i) (e.token i) [] e.S L sum e.msg)) s P := by
  let ct : Request G := ⟨k.r.kid, muAt g k.r.pk e.msg, [], e.S, L, sum⟩
  refine J.toWp.among (fun _ => 0) (fun E t => t.2 = s.2 ∧ t.1.named = nm ∧ t.1.vouched = s.1.vouched ∧
    (∀ i ∈ e.S, (∃ c, t.1.keys (e.key i) = some c ∧ Serves k i (if i ∈ E then 0 else e.cost) c) ∧
      t.1.tokens (e.token i) = some (tokenOf g e u k i (if i ∈ E then some ct else none))) ∧
    ∀ i ∈ E, (i, k.r, e.msg, ct) ∈ t.1.revealed) ?_ ⟨rfl, b.1, rfl, fun i hi => ?_, nofun⟩ ?_
  · rintro E hE j hj jE - ⟨m, z⟩ ⟨rfl, n, v, al, rv⟩
    dsimp only at n v al rv
    obtain ⟨⟨c, kc, sc⟩, tj⟩ := al j hj
    rw [if_neg jE] at sc tj
    obtain ⟨w, dn⟩ := sc.2.2.1
    refine J.does trivial (do_reveal kc dn tj ⟨sc.2.1, ok.1, (sc.D.trans hD).symm ▸ ok.2.1, sc.1.symm ▸ hj, rfl, rfl,
      sc.1.symm ▸ (hL j hj).symm, sc.2.2.2.2⟩ ?_)
    dsimp only
    rw [sc.kid]
    refine ⟨by rw [b.2.2]; rfl, rfl, n, v, fun i hi => ?_, fun i hi => ?_⟩
    · dsimp only [Mem.afterReveal]
      by_cases ij : i = j
      · subst ij
        rw [update_self, update_self, if_pos (mem_insert_self ..), if_pos (mem_insert_self ..)]
        exact ⟨⟨_, rfl, sc.room _ fun _ => Nat.zero_le _⟩, rfl⟩
      · rw [update_of_ne fun c => ij (key_inj ok hi hj c), update_of_ne fun c => ij (token_inj hi hj c)]
        simpa only [mem_insert, ij, false_or] using al i hi
    · dsimp only [Mem.afterReveal]
      rcases mem_insert.1 hi with rfl | hi
      · rw [sc.1, sc.2.2.2.1]; exact .head _
      · exact .tail _ (rv i hi)
  · rw [if_neg (notMem_empty i), if_neg (notMem_empty i)]; exact ⟨ks i hi, tk i hi⟩
  · rintro ⟨m, z⟩ ⟨rfl, n, v, al, rv⟩
    simp only [ite_self]
    refine hp m n v fun i hi => ?_
    have := al i hi
    rw [if_pos hi, if_pos hi] at this
    exact ⟨this.1, this.2, rv i hi⟩
variable (g e u nm st k) in
/-- The response of party i at the challenge c, with the masks under the digest β. -/
def reply (c : Fin 256 → ℤ) (β : Dig) (i : Party G) : Share :=
  rot (byPlace e.S u.spin i) (modq (u.y i).1) + scale c (weight e.S i • shareOf e u st i) + signed e.S i fun j =>
    if j ∈ e.S.erase i then (fun a b => (hv g (.pair (nm a b) (.mask k.r.kid β a b)) : Share)) (min i j) (max i j) else 0
theorem answer_loop (J : Core I K g u.a e.D) (ok : e.Ok) (hD : k.r.D = e.D)
    {ct : Request G} (spin : hv g (.spin ct.kid ct.mu ct.salt ct.S ct.L) = u.spin) (sym : ∀ i ∈ e.D, ∀ j ∈ e.D, nm i j = nm j i)
    (hS : ct.S = e.S) (hL : ∀ i ∈ e.S, ct.L i = (sent g e u k i).1) {c' : Bytes}
    (hc : take 48 (fv g (point u.a.2 (G.row #e.D) ct (byPlace e.S u.spin) (padsAt g e.S (.token k.r.kid) 0))) = c')
    (peak : G.Peak (sampleInBall (fv g c'))) {s : St G} (b : Base nm s)
    (al : ∀ i ∈ e.S, (∃ c, s.1.keys (e.key i) = some c ∧ Serves k i 0 c) ∧ s.1.tokens (e.token i) = some (tokenOf g e u k i (some ct)))
    (sec : ∀ i ∈ e.S, s.2.y (e.token i) = modq (u.y i).1 ∧ s.2.F (e.key i) = shareOf e u st i) {P}
    (hp : ∀ β, ∀ m : Mem G, m.vouched = s.1.vouched → m.revealed = s.1.revealed → (∀ i ∈ e.S, (i, ct, sampleInBall (fv g c')) ∈ m.charged) →
      P (fun i => if i ∈ e.S then reply g e u nm st k (sampleInBall (fv g c')) β i else 0) (m, s.2)) :
    J.W (among e.S 0 fun i => do got (← ask (.answer (e.token i) 0)).1) s P := by
  refine J.toWp.among (reply g e u nm st k (sampleInBall (fv g c')) (hv g (.bind (G.row #e.D).b ct c')))
    (fun E t => t.2 = s.2 ∧ t.1.named = nm ∧ t.1.vouched = s.1.vouched ∧ t.1.revealed = s.1.revealed ∧
    (∀ i ∈ e.S, (∃ c, t.1.keys (e.key i) = some c ∧ Serves k i 0 c) ∧
      (i ∉ E → t.1.tokens (e.token i) = some (tokenOf g e u k i (some ct)))) ∧
    ∀ i ∈ E, (i, ct, sampleInBall (fv g c')) ∈ t.1.charged) ?_ ⟨rfl, b.1, rfl, rfl, fun i hi => ⟨(al i hi).1, fun _ => (al i hi).2⟩, nofun⟩ ?_
  · rintro E hE j hj jE - ⟨m, z⟩ ⟨rfl, n, v, r, al, ch⟩
    dsimp only at v n r al ch
    obtain ⟨⟨c, kc, sc⟩, tj⟩ := al j hj
    have cD : c.D = e.D := sc.D.trans hD
    have ct' : c.token = Label.token k.r.kid := funext fun i => by rw [Key.token, sc.kid]
    refine J.bind (J.does trivial (answers (tj jE) rfl kc (K := nm) (by rw [b.2.1]; exact n) (fun i hi => ?_) fun w c'' β hw hc' hβ => ?_))
    · rw [ct', hL i (hS ▸ hi)]; rfl
    rw [spin, hS] at hw
    rw [Key.row, cD, ct', hS, hw, hc] at hc'
    rw [Key.row, cD, hc'] at hβ
    subst hw hβ
    rw [hc']
    refine J.got (if_pos peak) ⟨?_, rfl, n, v, r, fun i hi => ?_, fun i hi => ?_⟩
    · rw [Setting.clip, if_pos peak, sc.1, sc.kid, hS, (sec j hj).1, show (tokenOf g e u k j (some ct)).key = e.key j from rfl,
        (sec j hj).2, reply]
      refine congrArg (_ + signed e.S j ·) (funext fun i => ?_)
      split_ifs with hi
      · have : nm j i = nm (min j i) (max j i) := by
          rcases le_total j i with l | l
          · rw [min_eq_left l, max_eq_right l]
          · rw [min_eq_right l, max_eq_left l]; exact sym j (ok.2.1 hj) i (ok.2.1 (mem_of_mem_erase hi))
        rw [this]
      · rfl
    · dsimp only [Mem.afterAnswer, tokenOf]
      by_cases ij : i = j
      · subst ij
        rw [update_self]
        exact ⟨⟨_, rfl, sc.room _ fun _ => Nat.zero_le _⟩, fun h => absurd (mem_insert_self ..) h⟩
      · rw [update_of_ne fun c => ij (key_inj ok hi hj c), update_of_ne fun c => ij (token_inj hi hj c)]
        exact ⟨(al i hi).1, fun h => (al i hi).2 fun c => h (mem_insert_of_mem c)⟩
    · dsimp only [Mem.afterAnswer]
      rcases mem_insert.1 hi with rfl | hi
      · rw [sc.1]; exact .head _
      · exact .tail _ (ch i hi)
  · rintro ⟨m, z⟩ ⟨rfl, -, v, r, -, ch⟩
    exact hp _ m v r ch
/-- The true sum less the pads decodes to the sum of the rounded images. -/
theorem decoded (fit : G.Fit eS) {pad : Party G → Cover} (h : ∀ i ∈ e.S, pad i = (hv g (.commit (.token k.r.kid i) 0)).2) :
    dec (lowPart (G.row #e.D).b (∑ i ∈ e.S, rot (byPlace e.S u.spin i) (if i ∈ e.S then sent g e u k i else 0).2 -
      ∑ i ∈ e.S, rot (byPlace e.S u.spin i) (pad i))) = nonces e u := by
  rw [nonces, ← (sums G e.S (byPlace e.S u.spin) pad).2 _ (fit.row _).2.1]
  refine congrArg (fun x => dec (lowPart _ (x - _))) (sum_congr rfl fun i hi => ?_)
  rw [if_pos hi, h i hi]; rfl
theorem session_run (J : Core I K g u.a e.D) (fit : G.Fit eS) (ok : e.Ok) (pos : Possible e u)
    (words : u.spin = spinAt e u g) (sym : ∀ i ∈ e.D, ∀ j ∈ e.D, nm i j = nm j i)
    (kept : Kept g e u nm st k) (peak : G.Peak (challenge e (fv g) u)) {s : St G} (h : Ready e u nm st k s) {P}
    (hp : ∀ t ct, t.1.vouched = s.1.vouched → ct.S = e.S → (∀ i ∈ e.S, (i, k.r, e.msg, ct) ∈ t.1.revealed ∧
      (i, ct, challenge e (fv g) u) ∈ t.1.charged) → P (signature e (fv g) u) t) : J.W (session e u.a.2 k) s P := by
  obtain ⟨⟨hD, -, kt, kpk⟩, kid, -⟩ := kept
  have spin : hv g (.spin k.r.kid (muAt g k.r.pk e.msg) [] e.S fun i => (if i ∈ e.S then sent g e u k i else 0).1) = u.spin := by
    rw [words, spinAt, ← kid, kpk, kt]
    refine congrArg (fun L => hv g (.spin k.r.kid _ [] e.S L)) (funext fun j => ?_)
    split_ifs <;> rfl
  unfold session
  refine J.bind (commit_loop J pos hD h ?_)
  rintro ⟨m1, z1⟩ b v1 ks f tk
  refine J.bind (J.bind (J.hashH (J.bind (J.hashH (J.pure (J.bind (J.hashG ?_)))))))
  erw [spin]
  refine J.bind (reveal_loop J ok hD (fun i hi => by dsimp only; rw [if_pos hi]) b (fun i hi => ks ▸ (h.2.2 i hi).1) (fun i hi => (tk i hi).1) ?_)
  intro ct m2 n2 v2 al
  have tl : take 48 (fv g (muAt g k.r.pk e.msg ++ w1Encode (highBits (commitment e u)))) = tilde e (fv g) u := by
    rw [tilde, mu, muAt, kpk, kt]
  have hc : take 48 (fv g (point u.a.2 (G.row #e.D) ct (byPlace e.S u.spin) (padsAt g e.S (.token k.r.kid) 0))) = tilde e (fv g) u := by
    rw [point, ← tl]
    dsimp only [ct]
    rw [decoded fit (pad := padsAt g e.S (.token k.r.kid) 0) fun i hi => if_pos hi]; rfl
  refine J.bind (answer_loop (st := st) J ok hD (ct := ct) spin sym rfl (fun i hi => by dsimp only [ct]; rw [if_pos hi]) hc peak
    (s := (m2, z1)) ⟨n2, b.2⟩ (fun i hi => ⟨(al i hi).1, (al i hi).2.1⟩) (fun i hi => ⟨(tk i hi).2, f ▸ (h.2.2 i hi).2⟩) ?_)
  intro β m3 v3 r3 ch
  refine J.bind (J.toWp.among (fun i => hv g (.commit (.token k.r.kid i) 0)) (fun _ t => t = (m3, z1)) ?_ rfl ?_)
  · rintro E - j - - - _ rfl; exact J.hashG ⟨rfl, rfl⟩
  rintro _ rfl
  dsimp only
  rw [decoded fit fun i hi => by rw [if_pos hi], ← shift, ← commitment]
  refine J.bind (J.bind (J.hashH (J.bind (J.hashH (J.pure (J.pure ?_))))))
  have ez : ∑ i ∈ e.S, (if i ∈ e.S then reply g e u nm st k (sampleInBall (fv g (tilde e (fv g) u))) β i else 0) +
      rot (shift e u) (Pi.single 0 1) = response e (fv g) u := by
    rw [sum_congr rfl fun i hi => if_pos hi]
    exact congrArg (· + _) (joins G e.D e.S (fun j => modq (u.x j).1) st (byPlace e.D u.turn) (byPlace e.S u.spin)
      (fun i => modq (u.y i).1) _ (fun a b => hv g (.pair (nm a b) (.mask k.r.kid β a b))) fit.few.2.2
      ((Nat.zero_le _).trans_lt fit.few.1) fit.few.2.1 ok.1)
  have := hp (m3, z1) ct (v3.trans (v2.trans v1)) rfl fun i hi => ⟨r3 ▸ (al i hi).2.2, ch i hi⟩
  dsimp only
  rw [show take 64 (fv g (take 64 (fv g k.r.pk) ++ e.msg)) = muAt g k.r.pk e.msg from rfl, tl, ez, kt]
  exact this
end Flurry.Wit.Full
