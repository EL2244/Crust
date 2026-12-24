import MoulinProg.SFirstD
import MoulinProg.SEng
/-! The store after the call first. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Classical

theorem word_eq {a b : Vec} {x y : Nat} (h : ∀ k, k < 8 → rd a (x + k) = rd b (y + k)) : word a x = word b y :=
  le_same fun k hk => by rw [getD_toList, getD_toList, h k hk]
theorem Has.moved {a b : Vec} {x y : Nat} {l : Bytes} (h : Has a x l) (hs : y + l.length ≤ b.size) (e : ∀ k, k < l.length → rd b (y + k) = rd a (x + k)) :
    Has b y l := has_iff.2 ⟨hs, fun k hk => (e k hk).trans ((has_iff.1 h).2 k hk)⟩
theorem len_y (y : Y) : (bytesOf y).length = 64 := by simp [bytesOf]
theorem task_le {t : E2E.Head} (h : TaskOk t) (nm : Option Y) : (encTask t nm).length ≤ 5100 := by
  have a : ((nm.map (1 :: bytesOf ·)).getD [0]).length ≤ 65 := by cases nm <;> simp [bytesOf]
  have b : ((t.kh.map (1 :: encKey ·)).getD [0]).length ≤ 4641 := by
    cases e : t.kh with
    | none => simp
    | some k => simp [encKey, rhoBytes, tab, length_encQ, h.2.2.2.2.2.2 k e]
  have c := h.2.2.2.2.2.1
  have z : (if t.kind = .batch then [] else Moulin.le 64 t.w).length ≤ 64 := by split <;> simp [length_le]
  simp only [encTask, List.length_append, List.length_cons, List.length_nil, List.length_map, length_le] at a b ⊢
  omega
/-- The parameters read only places 1 to 8, 10 and 16 to 296. -/
theorem Hdr.renewed {R : Par} {i : Place} {ep es mx : Nat} {hd hd' px px' sx sx' : Vec} (h : Hdr R i ep es mx hd px sx)
    (hs : R.places.length ≤ 256) (s : hd'.size = 608) (b : Bnd hd' 256) (e : ∀ k, k < 296 → k ≠ 9 → rd hd' k = rd hd k)
    (p : px'.size = px.size ∧ Bnd px' 256) (q : sx'.size = sx.size ∧ Bnd sx' 256) : Hdr R i ep es mx hd' px' sx' := by
  have w : ∀ x, 16 ≤ x → x + 8 ≤ 296 → word hd' x = word hd x := fun x h1 h2 => word_eq fun k hk => e _ (by omega) (by omega)
  refine ⟨⟨h.me, s, b, ?_, h.places.moved (by simp; omega) fun k hk => e _ (by simp at hk; omega) (by omega)⟩, h.ok, ?_, ?_, p.2, q.2⟩
  · rw [e 1, e 2, e 3, e 4, e 5, e 6, e 7, e 8, e 10]; exact h.par
    all_goals omega
  · rw [w 272 (by omega) (by omega), p.1]; exact h.out
  · rw [w 280 (by omega) (by omega), w 288 (by omega) (by omega), q.1]; exact h.eng

variable {o : Ops} {W : Num → Com} {U : Setup} {P : SP} {inp : Bytes} {pub sec hd ks px sx res pub' sec' : Vec}
/-- The keys after the call. -/
structure NewKeys (o : Ops) (U : Setup) (P : SP) (inp : Bytes) (sec ks : Vec) : Prop where
  size : ks.size = 75048 ∧ Bnd ks 256
  same : ∀ k, k = 1184 ∨ (46376 ≤ k ∧ k < 75048) → rd ks k = rd sec k
  sv : P.hd.kind = .keygen → Has ks 1192 P.sv
  pk : ∀ j ∈ (U.par P.hd).places, j ≠ P.i → pkAt ks j = newPk o U P inp j
  rk : ∀ j ∈ partners (U.par P.hd) P.i, rkAt ks j = newRk o U P inp j
  seed : ∀ c, c < nSeeds (U.par P.hd) P.i → seedAt ks c = derive o P.sv (.seed (th1 o U P inp) P.i c)
  nil : Nil ks 0 1184 ∧ Nil ks 38184 46376
theorem NewKeys.keys (k : NewKeys o U P inp sec ks) (hp : Pub eng W U P pub sec) (hl : Live U P pub sec)
    (hr : Has hd 480 (bytesOf (ridOf o U P inp))) :
    Keys o (U.par P.hd) P.i (ridOf o U P inp) (view (alone (U.par P.hd) P.i).C P.ω P.i (joinOf o U P inp)).s P.share hd ks := by
  refine keys_fetch k.size hr k.rk (fun j hj ne => k.pk j (List.mem_append_left _ hj) ne) fun a b => ⟨hp.adm.share a b, ?_, ?_⟩
  · have w := (hl.share a b).1
    exact ⟨by rw [k.size.1]; decide, fun n hn => (le_same fun t ht => by rw [getD_toList, getD_toList, k.same _ (by omega)]).trans (w.2 n hn)⟩
  · have w := (hl.share a b).2
    exact ⟨by rw [k.size.1], fun n hn => (le_same fun t ht => by rw [getD_toList, getD_toList, k.same _ (by omega)]).trans (w.2 n hn)⟩
theorem NewKeys.binds (k : NewKeys o U P inp sec ks) : bindsOf o (U.par P.hd) P.i (ridOf o U P inp) P.nonce ks = hashesOf o U P inp := by
  refine congr (congrArg _ (List.map_congr_left fun c hc => by rw [k.seed c (List.mem_range.1 hc)])) ?_
  show List.map _ (if P.hd.kind = .batch then _ else _) = _
  split
  · exact List.map_congr_left fun j hj => by rw [k.rk j hj]
  · rfl

theorem first_state {t : RunSt} (hp : Pub eng W U P pub sec) (hl : Live U P pub sec) (hu : Unready pub) (hh : Hello U P pub sec)
    (ht : t.tr P.i = [] ∧ t.join P.i = some (joinOf o U P inp) ∧ t.dead P.i = false) (h256 : (U.par P.hd).places.length ≤ 256)
    (k : NewKeys o U P inp sec ks) (h1 : hd.size = 608 ∧ ∀ n, n < 480 → rd hd n = rd pub (6560 + n))
    (hr : Has hd 480 (bytesOf (ridOf o U P inp))) (hth : Has hd 544 (bytesOf (th1 o U P inp)))
    (he : Hdr (U.par P.hd) P.i (eng.ep (U.par P.hd)) (eng.es (U.par P.hd)) (eng.mx (U.par P.hd)) hd px sx)
    (st : eng.St o (U.par P.hd) P.i (view (alone (U.par P.hd) P.i).C P.ω P.i (joinOf o U P inp)).s P.share (keyOr P) [] px sx)
    (wr : Wrote ((U.par P.hd).send (view (alone (U.par P.hd) P.i).C P.ω P.i (joinOf o U P inp)) P.share P.i []) [] 0 (eng.mx (U.par P.hd)) hd sx res)
    (zp : px.size = pub.size - 104704) (zs : sx.size = sec.size - 75048)
    (p1 : pub'.size = pub.size ∧ Bnd pub' 256 ∧ rd pub' 0 = 2 ∧ rd pub' 6569 = 2 ∧ word pub' 6864 = rd res 2 ∧ word pub' 6872 = rd res 3)
    (p2 : ∀ n, (1 ≤ n ∧ n < 6560) ∨ (7168 ≤ n ∧ n < 104704) → rd pub' n = rd pub n)
    (p3 : ∀ n, n < 608 → n ≠ 9 → n < 304 ∨ 320 ≤ n → rd pub' (6560 + n) = rd hd n)
    (p4 : ∀ n, n < word hd 272 → rd pub' (104704 + n) = rd px n)
    (s1 : sec'.size = sec.size ∧ Bnd sec' 256) (s2 : ∀ n, n < 75048 → rd sec' n = rd ks n)
    (s3 : ∀ n, n < word hd 288 → rd sec' (75048 + n) = rd sx n) :
    State eng W U o (afterFirst o U P inp t) pub' sec' := by
  have z := hp.size
  have o1 := he.out
  have o2 := he.eng
  have eh : ∀ n, n < 608 → rd (hdOf pub') n = rd pub' (6560 + n) := fun n hn => rd_slice_lt hn
  have sh : (hdOf pub').size = 608 := size_slice (by omega)
  have ek : ksOf sec' = ks := slice_eq (by omega) k.size.1 fun n hn => by rw [Nat.zero_add, s2 n hn]
  have sp : (pxOf pub').size = px.size := by rw [zp, ← p1.1]; exact size_slice (by omega)
  have ss : (sxOf sec').size = sx.size := by rw [zs, ← s1.1]; exact size_slice (by omega)
  have ep : ∀ n, n < word hd 272 → rd (pxOf pub') n = rd px n := fun n hn => (rd_slice_lt (by omega)).trans (p4 n hn)
  have es : ∀ n, n < word hd 288 → rd (sxOf sec') n = rd sx n := fun n hn => (rd_slice_lt (by omega)).trans (s3 n hn)
  have old : ∀ n, 6560 ≤ n → n < 7040 → n ≠ 6569 → n < 6864 ∨ 6880 ≤ n → rd pub' n = rd pub n := fun n a b c d => by
    have := p3 (n - 6560) (by omega) (by omega) (by omega)
    rw [h1.2 _ (by omega), show 6560 + (n - 6560) = n by omega] at this
    exact this
  have y := len_y
  have r' : Has pub' 7040 (bytesOf (ridOf o U P inp)) := hr.moved (by rw [y]; omega) fun n hn => by
    rw [y] at hn; rw [show 7040 + n = 6560 + (480 + n) by omega, p3 _ (by omega) (by omega) (by omega)]
  have hd' := he.renewed h256 sh p1.2.1.slice (fun n a b => by rw [eh n (by omega), p3 n (by omega) b (by omega)])
    ⟨sp, p1.2.1.slice⟩ ⟨ss, s1.2.slice⟩
  have tl := hp.task
  have hl' : (head W (Fin.ofNat _ P.p.1) ++ [P.p.2.val]).length = 13 := by simp [head]
  have a := hp.adm
  have tk : (encTask P.hd P.name).length ≤ 5100 := task_le a.task _
  refine ⟨.inr ⟨⟨⟨a.com, a.ok, a.me, a.task, a.who, a.sorted, a.named, a.unnamed, a.writes, a.share, a.desc⟩, by omega, ⟨p1.2.1, s1.2⟩, hd',
    ⟨tl.1.keep p1.1 fun n x x' => p2 n (by omega), (word_eq fun n hn => old _ (by omega) (by omega) (by omega) (by omega)).trans tl.2⟩,
    hp.head.keep p1.1 fun n x x' => old n (by omega) (by omega) (by omega) (by omega),
    hp.nonce.keep p1.1 fun n x x' => by rw [y] at x'; exact old n (by omega) (by omega) (by omega) (by omega), fun q hq => ?_⟩,
    .inr (.inl ⟨p1.2.2.1, ⟨⟨hl.alive.1, by rw [s2 _ (by omega), k.same _ (.inl rfl)]; exact hl.alive.2⟩, p1.2.2.2.1, fun u v => ?_⟩,
      ⟨by rw [old _ (by omega) (by omega) (by omega) (by omega)]; exact hu.1, by rw [old _ (by omega) (by omega) (by omega) (by omega)]; exact hu.2.1,
        fun n u v => by rw [p2 n (by omega)]; exact hu.2.2 n u v⟩,
      ridOf o U P inp, joinOf o U P inp, ⟨⟨rfl, r'⟩, ?_, by rw [ek]; exact k.pk, fun u => absurd u (by show ¬ 3 ≤ 2; decide)⟩, ?_⟩)⟩,
    fun _ => ⟨fun n x x' => (s2 n (by omega)).trans (k.nil.1 n x x'), fun n x x' => (s2 n (by omega)).trans (k.nil.2 n x x')⟩,
    fun c => by have := p1.2.2.1; omega, fun c => by have := p1.2.2.1; omega⟩
  · rw [← hp.key q hq]
    refine congrArg _ (slice_congr p1.1 fun n hn => ?_)
    by_cases c : n = 6559
    · rw [c]; exact old 6560 (by omega) (by omega) (by omega) (by omega)
    · exact p2 _ (by omega)
  · have w := hl.share u v
    exact ⟨Wd.keep w.1 s1.1 fun n x x' => by rw [s2 n (by omega), k.same n (by omega)],
      Wd.keep w.2 s1.1 fun n x x' => by rw [s2 n (by omega), k.same n (by omega)]⟩
  · exact hth.moved (by rw [y]; omega) fun n hn => by
      rw [y] at hn; rw [show 7104 + n = 6560 + (544 + n) by omega, p3 _ (by omega) (by omega) (by omega)]
  · have f := hh.fresh
    have e0 : (afterFirst o U P inp t).t.tr (afterFirst o U P inp t).i = [] := ht.1
    refine ⟨⟨f.2.1, ht.2.2, ht.2.1, rfl, rfl, f.2.2.2.2.2.1, f.2.2.2.2.2.2⟩, by rw [e0]; exact ⟨rfl, stop_gt ..⟩, ?_,
      by show P.ω.1 = _ ∧ P.ω.2.1 = _; rw [f.2.2.2.1]; exact ⟨rfl, rfl⟩, ?_, ?_, fun u => ⟨?_, hh.sv.2⟩, ?_, ?_⟩
    · rw [ek]
      exact k.keys hp hl ((Has.shift (by omega) (by rw [y]; decide)).2 r')
    · rw [ek]; exact List.map_congr_left fun j hj => by rw [k.rk j hj]
    · rw [ek]
      show List.map _ _ = List.map _ (if P.hd.kind = .batch ∧ P.i ∈ (U.par P.hd).D then _ else _)
      refine List.map_congr_left fun c hc => (k.seed c ?_).symm
      unfold nSeeds
      split at hc
      · next d => rw [if_pos (show (U.par P.hd).kind = .batch ∧ _ from d)]; exact List.mem_range.1 hc
      · cases hc
    · have := hh.sv.2
      exact (k.sv u).moved (by show 1192 + P.sv.length ≤ _; omega) fun n hn => s2 _ (by change n < P.sv.length at hn; omega)
    · rw [e0]
      exact eng.frame _ _ _ _ _ _ _ _ _ _ _ _ he st sp ss ep fun n _ hn => es n hn
    · rw [e0]
      exact ⟨wr.sent.1.keep ss fun n _ hn => es n (by have := wr.sent.2; have := he.eng; have : 8192 ≤ outEnd (U.par P.hd) := (by unfold outEnd extAt kitAt; split <;> omega); omega), wr.sent.2, p1.2.2.2.2.1.trans wr.res.2.2.1,
        p1.2.2.2.2.2.trans wr.res.2.2.2⟩
end Threshold.JPf
