import MoulinProg.SOpenA
import MoulinProg.SAdm
/-! What a start hands to round 1, and what comes of it. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
/-- What a start has at hand when its task has passed: P is the process that round 1 makes. -/
structure Opening (W : Num → Moulin.Com) (U : Setup) (P : SP) (seed hedge : Bytes) (eks : Place → Bytes) (file : Option File)
    (hd kt tk msg priv : Vec) (lo hi : Nat) : Prop where
  adm : Adm W U P
  params : Params (U.par P.hd) P.i hd
  low : rd hd 9 = 1 ∧ rd hd 11 = 0 ∧ rd hd 12 = 0
  head : Has hd 336 (Moulin.head W (Fin.ofNat _ P.p.1) ++ [P.p.2.val])
  kt_ok : kt.size = 6560 ∧ Bnd kt 256 ∧ ∀ k, P.hd.kh = some k → kt.toList = keyBytes k
  tk_ok : tk.toList = encTask P.hd P.name ∧ tk.size ≤ 4928 ∧ Bnd tk 256
  seed_ok : Octs 64 seed ∧ Octs 64 hedge
  msg_ok : Bnd msg 256 ∧ Has msg 0 (Kem.keyGen seed).1 ∧ EksAt msg lo hi (keyPlaces (U.par P.hd) P.i) eks
  priv_ok : Bnd priv 256 ∧ ∃ disk : Option File, priv.toList = secretOf (Kem.keyGen seed).2 hedge ++ (disk.map (fileSec W P.p)).getD [] ∧
    (disk = file ∨ (disk = none ∧ (∀ j ∈ (U.par P.hd).places, j ≠ P.i → j ∈ keyPlaces (U.par P.hd) P.i) ∧ (P.hd.kind ≠ .keygen → P.i ∉ (U.par P.hd).S)))
  file_ok : ∀ y, file = some y → FileOk W P.p y
  old : ∀ j ∈ (U.par P.hd).places, j ≠ P.i → j ∉ keyPlaces (U.par P.hd) P.i →
    file.isSome ∧ ∃ j' : Fin 128, j = oldId j' ∧ j'.val < (comAt W P.p.1).N ∧ j' ≠ P.p.2
  held : P.hd.kind ≠ .keygen → P.i ∈ (U.par P.hd).S → file.isSome
/-- The outcome of j_open. -/
def Opened (W : Num → Moulin.Com) (U : Setup) (o : Ops) (c : Prop) (r : RAns K × SP) (a b n : Nat) (pub sec hd : Vec) (ms : Events) : Prop :=
  hd.size = 608 ∧ Bnd hd 256 ∧ word hd 272 < 2 ^ 40 ∧
  (c → ms = [.reveal (outOf r.1)] ∧ n = (outOf r.1).length ∧ 0 < n ∧ Has pub (104704 + word hd 272) (outOf r.1) ∧ rd pub 0 = 1 ∧
    State eng W U o r.2 pub sec ∧ ∃ x y, r.1 = .hello x y) ∧ (¬ c → ms = [] ∧ n = 0 ∧ pub = Lang.zeros a ∧ sec = Lang.zeros b)
theorem and3 {p q r : Prop} [Decidable p] [Decidable q] [Decidable r] : bit p &&& bit q &&& bit r = 1 ↔ q ∧ p ∧ r := by
  by_cases p <;> by_cases q <;> by_cases r <;> simp [bit, *]
theorem kind_byte (U : Setup) (t : E2E.Head) : kindOf (U.par t) = t.byte ∧ t.byte < 5 := by
  obtain ⟨k, _, _, _, _, _, kap, _⟩ := t
  cases k
  · exact ⟨rfl, (by decide : 1 < 5)⟩
  · exact ⟨rfl, by show (if kap = 0 then 2 else 4) < 5; split <;> decide⟩
  · exact ⟨rfl, (by decide : 3 < 5)⟩
theorem sizes_run {W : Num → Moulin.Com} (h : ∀ d, (W d).Fit) (d : Num) {t : E2E.Head} (k : t.kind ≠ .batch)
    (a : (W d).least ≤ t.S.length) : E2E.Sizes ((setup W h).com d) t := by
  rw [show (setup W h).com d = cmtOf (W d) d from congrArg (cmtOf · d.val) (comAt_val d)]
  exact ⟨Nat.le_trans (Nat.le_max_right ..) a, Nat.le_trans (Nat.le_max_left ..) a, fun c => absurd c k⟩
theorem secret_parts {seed hedge : Bytes} (hs : seed.length = 64) (hh : hedge.length = 64) :
    (secretOf (Kem.keyGen seed).2 hedge).length = 1248 ∧
    (secretOf (Kem.keyGen seed).2 hedge).take 1184 = (Kem.keyGen seed).2.take 1152 ++ (Kem.keyGen seed).2.drop 2368 ∧
    ∀ x, ((secretOf (Kem.keyGen seed).2 hedge ++ x).drop 1184).take 64 = hedge := by
  have l := Kem.length_dk hs
  have m : ((Kem.keyGen seed).2.take 1152 ++ (Kem.keyGen seed).2.drop 2368).length = 1184 := by simp; omega
  refine ⟨by rw [secretOf, List.length_append, m, hh], List.take_left' m, fun x => ?_⟩
  rw [secretOf, List.append_assoc, List.drop_left' m, List.take_left' hh]
theorem idle_blank (W U o) (a b : Nat) : Idle (Rep eng W U o) (.replicate a 0, .replicate b 0)
    [.commit ((Lang.zeros a).toList, (Lang.zeros b).toList), .reply [] []] := by
  rw [toList_zeros, toList_zeros]
  have z : (List.replicate a 0 : Bytes).headD 0 = 0 := by cases a <;> rfl
  exact idle_of z ⟨z, fun n _ _ => by
    show (List.replicate b 0 : Bytes).getD n 0 = 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl⟩
theorem shown_start {e : Moulin.Entry} (he : e ∈ [Moulin.Entry.keygen, .batch, .leave, .join]) (a : RAns K) : Spec.shown e a = [outOf a] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> exact if_pos (by decide)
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
    bit (n ≠ 0) * (104704 + word hd 272) + n ≤ pub.size ∧
    let l : Events := ms ++ [.commit (pub.toList, sec.toList), .reply (slice pub (bit (n ≠ 0) * (104704 + word hd 272)) n).toList []]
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
  he : ek i.val = (Kem.keyGen seed).1
  h1 : ∀ j, j < (W d).N → Octs 1184 (ek j)
  h2 : ∀ j, j < (W d').N → Octs 1184 (ek' j)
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
      let r := hello o U (d, i) t.1 t.2 (num (coins.drop 64)) (yAt coins 0) (ek i) (Kem.keyGen seed).2 hedge (keyAt e ek ek') file
      Acts W (Rep eng W U o) e (.replicate a 0, .replicate b 0) (r.1, r.2, none) l
    else Idle (Rep eng W U o) (.replicate a 0, .replicate b 0) l
end Threshold.JPf
