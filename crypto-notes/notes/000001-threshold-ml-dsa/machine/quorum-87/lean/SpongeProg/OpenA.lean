import SpongeProg.Caps
import MoulinProg.SOpenB
/-! What a start hands to round 1, and the store after it. -/
namespace Threshold.JPf.Ora
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Num Threshold.Code Classical
open Threshold.Moulin hiding encI
open Threshold.Moulin.Spec hiding call hello first
open Threshold.JCode hiding j_makee j_caps j_open j_keygene j_batche j_leavee j_joine j_pairs j_rekey j_firste
open Threshold.Moulin.Ora Threshold.JCode.Ora
variable [Kit]

/-- The arrays that round 1 leaves, by their contents. -/
structure Left (W : Num → Moulin.Com) (U : Setup) (P : SP) (seed : Bytes) (file : Option File) (pub sec hd kt : Vec) : Prop where
  adm : Adm W U P
  fits : room eng U P.hd pub.size sec.size
  params : Params (U.par P.hd) P.i hd
  words : word hd 272 = 292896 + eng.ep (U.par P.hd) ∧ word hd 280 = outEnd (U.par P.hd) ∧
    word hd 288 = word hd 280 + eng.es (U.par P.hd) ∧ word hd 296 = (encTask P.hd P.name).length
  low : rd hd 9 = 1 ∧ rd hd 11 = 0 ∧ rd hd 12 = 0
  head : Has hd 336 (Moulin.head W (Fin.ofNat _ P.p.1) ++ [P.p.2.val])
  nonce : Has hd 416 (bytesOf P.nonce)
  bnd : Bnd pub 256 ∧ Bnd sec 256
  top : rd pub 0 = 1 ∧ (∀ k, k < 8736 → rd pub (1 + k) = rd kt k) ∧ ∀ k, 1 ≤ k → k < 608 → rd pub (8736 + k) = rd hd k
  kt_ok : kt.size = 8736 ∧ ∀ k, P.hd.kh = some k → kt.toList = keyBytes k
  ek : Octs 64 seed ∧ P.dk = (keyGen seed).2 ∧ Has pub 9344 (keyGen seed).1 ∧ Has sec 0 (P.dk.take 1536 ++ P.dk.drop 3136)
  task : Has pub 10912 (encTask P.hd P.name)
  zero : (∀ n, 17376 ≤ n → n < 108800 + word hd 272 → rd pub n = 0) ∧ ∀ n, 85672 ≤ n → n < 85672 + word hd 288 → rd sec n = 0
  fresh : P.rid = none ∧ P.cs = none ∧ P.t = .init ∧ P.ω = zeroOm ∧ P.round = 1 ∧ P.phases = [] ∧ P.key = none
  alive : P.dead = false ∧ rd sec 1568 = 1
  sv : Has sec 1576 P.sv ∧ P.sv.length = 64
  cts : P.cts.map (·.1) = keyPlaces (U.par P.hd) P.i ∧ (∀ x ∈ P.cts, x.2.1.length = 1568 ∧ x.2.2.length = 32 ∧ Has sec (38568 + 32 * x.1.val) x.2.2) ∧
    Has pub (108800 + word hd 272 + 64) (P.cts.flatMap (·.2.1))
  pk : ∀ j ∈ (U.par P.hd).places, j ≠ P.i → j ∉ keyPlaces (U.par P.hd) P.i → Has sec (1704 + 64 * j.val) (P.pk j) ∧ (P.pk j).length = 64
  share : P.hd.kind ≠ .keygen → P.i ∈ (U.par P.hd).S → W8 sec 46760 3968 P.share.sec.p ∧ W4 sec 78504 1792 P.share.sec.q
theorem Left.state {W U P seed file pub sec hd kt} (o : Ops) (h : Left W U P seed file pub sec hd kt) : State eng W U o P pub sec := by
  obtain ⟨f1, f2, f3, f4⟩ := h.fits
  obtain ⟨w1, w2, w3, w4⟩ := h.words
  obtain ⟨t0, t1, t2⟩ := h.top
  have hl := places_le h.adm.sorted
  have sh : (hdOf pub).size = 608 := size_slice (by omega)
  have rh : ∀ k, 1 ≤ k → k < 608 → rd (hdOf pub) k = rd hd k := fun k a b => by rw [hdOf, rd_slice_lt b, t2 k a b]
  have wh : ∀ x, 1 ≤ x → x + 8 ≤ 608 → word (hdOf pub) x = word hd x := fun x a b => word_same fun k hk => rh _ (by omega) (by omega)
  have wp : ∀ x, 1 ≤ x → x + 8 ≤ 608 → word pub (8736 + x) = word hd x := fun x a b =>
    word_same fun k hk => by rw [Nat.add_assoc, t2 _ (by omega) (by omega)]
  have mv : ∀ x b, 1 ≤ x → Has hd x b → Has pub (8736 + x) b := fun x b a c => has_move c (by have := c.1; have := h.params.size; omega)
    fun k hk => by rw [Nat.add_assoc, t2 _ (by omega) (by have := c.1; have := h.params.size; omega)]
  have sp : (pxOf pub).size = pub.size - 108800 := size_slice (by omega)
  have ss : (sxOf sec).size = sec.size - 85672 := size_slice (by omega)
  refine ⟨.inr ⟨⟨h.adm, ⟨by omega, by omega⟩, h.bnd,
    ⟨params_same h.params hl sh h.bnd.1.slice fun k a b => rh k a (by omega), h.adm.ok, ?_, ?_, h.bnd.1.slice, h.bnd.2.slice⟩,
    ⟨h.task, (wp 296 (by omega) (by omega)).trans w4⟩, mv 336 _ (by omega) h.head, mv 416 _ (by omega) h.nonce, fun k hk => ?_⟩,
    .inl ⟨t0, ⟨h.alive, (t2 9 (by omega) (by omega)).trans (h.low.1.trans h.fresh.2.2.2.2.1.symm), h.share⟩,
      ⟨(t2 11 (by omega) (by omega)).trans h.low.2.1, (t2 12 (by omega) (by omega)).trans h.low.2.2, fun n a b => h.zero.1 n a (by omega)⟩,
      h.fresh, ⟨seed, h.ek⟩, h.sv, ⟨h.cts.1, fun n x e => ?_⟩, fun j a b c => ?_, ?_, ?_⟩⟩, .one t0⟩
  · rw [wh 272 (by omega) (by omega), sp]; omega
  · rw [wh 280 (by omega) (by omega), wh 288 (by omega) (by omega), ss]; omega
  · rw [← h.kt_ok.2 k hk]
    exact congrArg Array.toList (slice_eq (by omega) h.kt_ok.1 t1)
  · have m := h.cts.2.1 x (List.mem_of_getElem? e)
    refine ⟨m.1, m.2.1, ?_, m.2.2⟩
    rw [show word pub 9008 = word hd 272 from wp 272 (by omega) (by omega)]
    exact has_flat_at (fun z hz => (h.cts.2.1 z hz).1) h.cts.2.2 n x e
  · obtain ⟨a1, a2⟩ := h.pk j a b c
    have := j.isLt
    exact has_cut ((Has.shift (o := 0) (by omega) (by omega)).2 (by rwa [Nat.zero_add])) a2
  · intro n hn
    rw [show word pub 9008 = word hd 272 from wp 272 (by omega) (by omega)] at hn
    rw [pxOf, rd_slice_lt (by omega)]; exact h.zero.1 _ (by omega) (by omega)
  · intro n hn
    rw [show word pub 9024 = word hd 288 from wp 288 (by omega) (by omega)] at hn
    rw [sxOf, rd_slice_lt (by omega)]; exact h.zero.2 _ (by omega) (by omega)
/-- What a start has at hand when its task has passed: P is the process that round 1 makes. -/
structure Opening (W : Num → Moulin.Com) (U : Setup) (P : SP) (seed hedge : Bytes) (eks : Place → Bytes) (file : Option File)
    (hd kt tk msg priv : Vec) (lo hi : Nat) : Prop where
  adm : Adm W U P
  params : Params (U.par P.hd) P.i hd
  low : rd hd 9 = 1 ∧ rd hd 11 = 0 ∧ rd hd 12 = 0
  head : Has hd 336 (Moulin.head W (Fin.ofNat _ P.p.1) ++ [P.p.2.val])
  kt_ok : kt.size = 8736 ∧ Bnd kt 256 ∧ ∀ k, P.hd.kh = some k → kt.toList = keyBytes k
  tk_ok : tk.toList = encTask P.hd P.name ∧ tk.size ≤ 6464 ∧ Bnd tk 256
  seed_ok : Octs 64 seed ∧ Octs 64 hedge
  msg_ok : Bnd msg 256 ∧ Has msg 0 (keyGen seed).1 ∧ EksAt msg lo hi (keyPlaces (U.par P.hd) P.i) eks
  priv_ok : Bnd priv 256 ∧ ∃ disk : Option File, priv.toList = secretOf (keyGen seed).2 hedge ++ (disk.map (fileSec W P.p)).getD [] ∧
    (disk = file ∨ (disk = none ∧ (∀ j ∈ (U.par P.hd).places, j ≠ P.i → j ∈ keyPlaces (U.par P.hd) P.i) ∧ (P.hd.kind ≠ .keygen → P.i ∉ (U.par P.hd).S)))
  file_ok : ∀ y, file = some y → FileOk W P.p y
  old : ∀ j ∈ (U.par P.hd).places, j ≠ P.i → j ∉ keyPlaces (U.par P.hd) P.i →
    file.isSome ∧ ∃ j' : Fin 128, j = oldId j' ∧ j'.val < (comAt W P.p.1).N ∧ j' ≠ P.p.2
  held : P.hd.kind ≠ .keygen → P.i ∈ (U.par P.hd).S → file.isSome
/-- The outcome of j_open. -/
def Opened (W : Num → Moulin.Com) (U : Setup) (o : Ops) (c : Prop) (r : RAns K × SP) (a b n : Nat) (pub sec hd : Vec) (ms : Events) : Prop :=
  hd.size = 608 ∧ Bnd hd 256 ∧ word hd 272 < 2 ^ 40 ∧
  (c → ms = [.reveal (outOf r.1)] ∧ n = (outOf r.1).length ∧ 0 < n ∧ Has pub (108800 + word hd 272) (outOf r.1) ∧ rd pub 0 = 1 ∧
    State eng W U o r.2 pub sec ∧ ∃ x y, r.1 = .hello x y) ∧ (¬ c → ms = [] ∧ n = 0 ∧ pub = Lang.zeros a ∧ sec = Lang.zeros b)
theorem secret_parts {seed hedge : Bytes} (hs : seed.length = 64) (hh : hedge.length = 64) :
    (secretOf (keyGen seed).2 hedge).length = 1632 ∧
    (secretOf (keyGen seed).2 hedge).take 1568 = (keyGen seed).2.take 1536 ++ (keyGen seed).2.drop 3136 ∧
    ∀ x, ((secretOf (keyGen seed).2 hedge ++ x).drop 1568).take 64 = hedge := by
  have l := Kem.length_dk hs
  have m : ((keyGen seed).2.take 1536 ++ (keyGen seed).2.drop 3136).length = 1568 := by simp; omega
  refine ⟨by rw [secretOf, List.length_append, m, hh], List.take_left' m, fun x => ?_⟩
  rw [secretOf, List.append_assoc, List.drop_left' m, List.take_left' hh]
theorem idle_blank (W U o) (a b : Nat) : Idle (Rep eng W U o) (.replicate a 0, .replicate b 0)
    [.commit ((Lang.zeros a).toList, (Lang.zeros b).toList), .reply [] []] := by
  rw [toList_zeros, toList_zeros]
  have z : (List.replicate a 0 : Bytes).headD 0 = 0 := by cases a <;> rfl
  exact idle_of z ⟨z, fun n _ _ => by
    show (List.replicate b 0 : Bytes).getD n 0 = 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl⟩
theorem rep_of {W U o} {P : SP} {pub sec : Vec} (st : State eng W U o P pub sec) : Rep eng W U o (some P) (pub.toList, sec.toList) := by
  unfold Rep
  dsimp only
  rw [Array.toArray_toList, Array.toArray_toList]; exact st
theorem acts_hello {W U o} {r : RAns K × SP} {s : Store} {pub sec : Vec} {e : Moulin.Entry} (he : e ∈ [Moulin.Entry.keygen, .batch, .leave, .join])
    {x y} (hx : r.1 = .hello x y) (s0 : rd pub 0 = 1) (st : State eng W U o r.2 pub sec) :
    Acts W (Rep eng W U o) e s (r.1, r.2, none) [.reveal (outOf r.1), .commit (pub.toList, sec.toList), .reply (outOf r.1) []] := by
  obtain ⟨a, P⟩ := r
  dsimp only at hx st ⊢
  have nb : rd pub 0 ≠ 5 := by omega
  have A := @acts_of W (Rep eng W U o) e s (pub.toList, sec.toList) (a, P, none) [outOf a] (outOf a) []
    (by rw [shown_start he]; exact List.prefix_refl _) rfl (fun _ h => nomatch h) (rep_of st)
    (fun _ _ _ _ c => by rw [show a = _ from c] at hx; cases hx) fun pk c => absurd c (not_born nb pk)
  exact A
/-- The events of a start that has called j_open. -/
theorem Opened.acts {W U o c r a b n pub sec hd ms} (h : Opened W U o c r a b n pub sec hd ms) [Decidable c] {e : Moulin.Entry}
    (he : e ∈ [Moulin.Entry.keygen, .batch, .leave, .join]) :
    bit (n ≠ 0) * (108800 + word hd 272) + n ≤ pub.size ∧
    let l : Events := ms ++ [.commit (pub.toList, sec.toList), .reply (slice pub (bit (n ≠ 0) * (108800 + word hd 272)) n).toList []]
    if c then Acts W (Rep eng W U o) e (.replicate a 0, .replicate b 0) (r.1, r.2, none) l
    else Idle (Rep eng W U o) (.replicate a 0, .replicate b 0) l := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  by_cases hc : c
  · obtain ⟨rfl, rfl, p, q, s0, st, x, y, hx⟩ := h4 hc
    rw [bit_pos (by omega), Nat.one_mul]
    refine ⟨q.1, ?_⟩
    simp only [if_pos hc, q.slice, List.singleton_append]
    exact acts_hello he hx s0 st
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h5 hc
    rw [bit_neg (by omega), Nat.zero_mul]
    refine ⟨Nat.zero_le _, ?_⟩
    simp only [if_neg hc, slice_zero, List.nil_append]
    exact idle_blank W U o a b
/-- The premises and the claim of Refines.start. -/
structure Given (W : Num → Moulin.Com) (d d' : Num) (i : Fin 128) (e : Moulin.Entry) (seed hedge : Bytes) (ek ek' : Nat → Bytes) (file : Option File)
    (x : Bytes × Bytes) (inp coins : Bytes) : Prop where
  hi : i.val < (W d).N
  hs : Octs 64 seed
  hh : Octs 64 hedge
  he : ek i.val = (keyGen seed).1
  h1 : ∀ j, j < (W d).N → Octs 1568 (ek j)
  h2 : ∀ j, j < (W d').N → Octs 1568 (ek' j)
  hf : ∀ y, file = some y → FileOk W (d, i) y ∧ bytesOf y.name = inp.take 64
  hg : Moulin.given W (d, i) e d d' ek ek' file = some x
  bi : IsBytes inp
  bc : IsBytes coins
def Started (W : Num → Moulin.Com) (h : ∀ d, (W d).Fit) (o : Ops) (d d' : Num) (i : Fin 128) (e : Moulin.Entry) (seed hedge : Bytes)
    (ek ek' : Nat → Bytes) (file : Option File) (a b : Nat) (inp coins : Bytes) (l : Events) : Prop :=
  let U := setup W h
  match taskOf e i d d' (W d) (W d') file inp (Moulin.bound o (if e = .leave then comDescrOf W d' ek' else comDescrOf W d ek)) with
  | none => Idle (Rep eng W U o) (.replicate a 0, .replicate b 0) l
  | some t => let me := if e = .join then newId i else oldId i
    if coins.length = 72 ∧ room eng U t.1 a b ∧ ∀ j ∈ keyPlaces (U.par t.1) me, keyTaken (keyAt e ek ek' j) then
      let r := hello o U (d, i) t.1 t.2 (num (coins.drop 64)) (yAt coins 0) (ek i) (keyGen seed).2 hedge (keyAt e ek ek') file
      Acts W (Rep eng W U o) e (.replicate a 0, .replicate b 0) (r.1, r.2, none) l
    else Idle (Rep eng W U o) (.replicate a 0, .replicate b 0) l
end Threshold.JPf.Ora
