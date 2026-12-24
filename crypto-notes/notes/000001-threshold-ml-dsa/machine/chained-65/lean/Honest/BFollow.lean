import Honest.Code
import Honest.BCall
import Honest.BOut
import Kem.Honest
import Moulin.JStepA
/-! The program text follows the specification in a session. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Lang Classical

/-- The relation of stores and processes that refines gives. -/
noncomputable def RepJ : (Num → Com) → Setup → Ops → Option SP → Store → Prop := choose refines
theorem repJ : Refines JCode.entry fits RepJ := (choose_spec refines).1
/-- The process x of the program text stands for P, after the answer a, with the stored share fl. -/
structure Tie (W : Num → Com) (U : Setup) (o : Ops) (J : Job) (i : Place) (x : PartyCode) (P : SP) (a : RAns K) (fl : Option File) : Prop where
  rep : RepJ W U o (some P) x.store
  clean : x.clean
  out : x.out = outOf a
  bytes : IsBytes x.out
  file : x.file = fl.map (J.bytesOfFile W i)
  ok : ∀ F, fl = some F → FileOk W (J.partySlot i) F
  report : ∀ d n k y, a = .report d n k y → x.store.1.take 1953 = 5 :: k.pk
  seeded : Seeded P
  party : P.p = J.partySlot i
variable {O : Oracle} {W : Num → Com} {h : ∀ d, (W d).Fit} {o : Ops} {J : Job}
attribute [local irreducible] session Job.run coordinator marks JCode.entry call hello
theorem sec_ne {p : Party} {x : File} (k : FileOk W p x) : fileSec W p x ≠ [] := fun e => by
  have := congrArg List.length e
  rw [fileSec, List.length_append, length_body, k.share.2] at this
  simp only [List.length_nil] at this; omega
theorem tie_of {U : Setup} {i : Place} {x : PartyCode} {fl : Option File} {e : Entry} {inp msg priv coins : Bytes} {r : Res}
    (A : Acts W (RepJ W U o) e x.store r (marks O (JCode.entry e) [x.store.1, x.store.2, inp, msg, priv, coins]))
    (c : x.clean) (f : x.file = fl.map (J.bytesOfFile W i)) (k : ∀ F, fl = some F → FileOk W (J.partySlot i) F)
    (b : IsBytes (outOf r.1)) (s : Seeded r.2.1) (p : r.2.1.p = J.partySlot i) :
    Tie W U o J i (x.act O e inp msg priv coins) r.2.1 r.1 (r.2.2.or fl) := by
  have hr := A.reply; have hf := A.file
  obtain ⟨a, P, F⟩ := r
  cases F with
  | none =>
    have e1 : (x.act O e inp msg priv coins).out = outOf a := by simp only [PartyCode.act, hr, List.headD_cons, if_pos]
    have e2 : (x.act O e inp msg priv coins).file = x.file := by simp only [PartyCode.act, hr, List.headD_cons, if_pos]
    exact ⟨A.next, ⟨c, A.fault, A.order⟩, e1, e1 ▸ b, e2.trans f, k, A.report, s, p⟩
  | some F =>
    have ok := hf F rfl
    have n := sec_ne ok; have l := st_length_filePub ok
    dsimp only at hr n l p ok
    have e1 : (x.act O e inp msg priv coins).out = outOf a := by
      simp only [PartyCode.act, hr, List.headD_cons, if_neg n]; rw [← l, List.drop_left]
    have e2 : (x.act O e inp msg priv coins).file = some (J.bytesOfFile W i F) := by
      simp only [PartyCode.act, hr, List.headD_cons, if_neg n]; rw [← l, List.take_left, Job.bytesOfFile, p]
    exact ⟨A.next, ⟨c, A.fault, A.order⟩, e1, e1 ▸ b, e2, fun G hG => by cases hG; exact p ▸ ok, A.report, s, p⟩
theorem Tie.act (hO : Tied O o) {i x P a fl} (T : Tie W (setup W h) o J i x P a fl) {e : Entry} (he : e ∈ [Entry.first, .step, .begin, .phase, .free])
    {inp msg : Bytes} (hi : IsBytes inp) (hm : IsBytes msg) : let r := call o (setup W h) P e inp msg
    Tie W (setup W h) o J i (x.act O e inp msg [] []) r.2.1 r.1 (r.2.2.or fl) := by
  intro r
  have he' : e ∈ [Entry.first, .step, .begin, .phase, .close, .handed, .free] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢
    rcases he with x | x | x | x | x <;> simp [x]
  have F := call_facts o (setup W h) T.seeded he inp msg
  exact tie_of ((repJ.call W h O o hO e he' inp msg x.store hi hm).2 P T.rep) T.clean T.file T.ok F.1 F.2.1 (F.2.2.trans T.party)
theorem made_eq {U : Setup} (S : J.C.Sound U) (i : Place) :
    J.made O i = ((Kem.keyGen (J.C.kem i)).1, secretOf (Kem.keyGen (J.C.kem i)).2 (J.C.hedge i)) := by
  obtain ⟨⟨l1, b1⟩, ⟨l2, b2⟩, -⟩ := S.2.2.1 i
  have := repJ.make O (J.C.kem i ++ J.C.hedge i) ⟨by rw [List.length_append, l1, l2], fun x hx => (List.mem_append.1 hx).elim (b1 x) (b2 x)⟩
  dsimp only at this
  rw [List.take_left' l1, List.drop_left' l1] at this
  rw [Job.made, this]; rfl
theorem keys_at {U : Setup} (S : J.C.Sound U) (j : Place) : J.keys O (128 ≤ j.val) (j.val % 128) = (Kem.keyGen (J.C.kem j)).1 := by
  have : Fin.ofNat 256 (j.val % 128 + if decide (128 ≤ j.val) = true then 128 else 0) = j := Fin.ext (by
    have := j.isLt
    show (_ + _) % 256 = _
    by_cases c : 128 ≤ j.val <;> simp only [c, decide_true, decide_false, if_true, Bool.false_eq_true, if_false] <;> omega)
  rw [Job.keys, this, made_eq S]
theorem keys_gen {U : Setup} (S : J.C.Sound U) (nw : Bool) (j : Nat) : ∃ s, J.keys O nw j = (Kem.keyGen s).1 := ⟨_, by rw [Job.keys, made_eq S]⟩
theorem task_facts {e : Entry} {me d d' : Nat} {c c' : Com} {file : Option File} {inp : Bytes} {z : Nat} {hd : E2E.Head} {nm : Option Y}
    (H : taskOf e me d d' c c' file inp z = some (hd, nm)) :
    (e = .keygen → hd.desc = d ∧ hd.kh = none ∧ nm = none) ∧ (e = .batch → hd.desc = d) ∧
    (e = .leave → hd.desc = d ∧ hd.newDesc = d' ∧ d < d') ∧ (e = .join → hd.desc = d' ∧ hd.newDesc = d ∧ d' < d) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp only [taskOf] at H
  · split at H
    · cases H; exact ⟨rfl, rfl, rfl⟩
    · cases H
  · obtain ⟨x, -, H⟩ := Option.bind_eq_some_iff.1 H
    split at H
    · cases H; rfl
    · cases H
  · obtain ⟨x, -, H⟩ := Option.bind_eq_some_iff.1 H
    split at H
    next c => cases H; exact ⟨rfl, rfl, c.2.2.2.2.2.1⟩
    · cases H
  · obtain ⟨x, -, H⟩ := Option.bind_eq_some_iff.1 H
    split at H
    next c => cases H; exact ⟨rfl, rfl, c.2.2.2.2⟩
    · cases H
theorem place_old {R : Par} (ok : R.Ok) (hk : R.kind ≠ .reshare) {i : Place} (hi : i ∈ R.places) : i.val < 128 := by
  rcases List.mem_append.1 hi with x | x
  · exact ok.S_old i x
  · by_cases p : R.pk
    · exact (ok.P_ok p).2.2.2 i x
    · rw [ok.N_nil hk p] at x; cases x
theorem old_of {i : Place} (c : i.val < 128) : oldId (Fin.ofNat 128 i.val) = i := Fin.ext (Nat.mod_eq_of_lt c)
theorem new_of {i : Place} (c : 128 ≤ i.val) : newId (Fin.ofNat 128 i.val) = i := Fin.ext (by
  have := i.isLt; show 128 + i.val % 128 = _; omega)
/-- The kind of the start at a place. -/
theorem partySlot_facts (S : Set O W h o J) {i : Place} (hi : i ∈ ((setup W h).par J.C.hd).places) :
    partyAt J.C.hd i = J.partySlot i ∧ (J.entry i = .join ↔ 128 ≤ i.val) ∧ (J.entry i = .leave ↔ J.C.hd.kind = .reshare ∧ i.val < 128) ∧
    ((J.C.hd.kind = .reshare ∧ (J.partySlot i).1 = J.C.hd.newDesc) ↔ 128 ≤ i.val) := by
  have F := task_facts (S.2.2.2.2 i hi).2.2.2
  have ok := S.2.1.1.1
  have lt := i.isLt
  have old : ∀ c : i.val < 128, J.C.hd.desc = J.own i → partyAt J.C.hd i = J.partySlot i := fun c e => by
    rw [partyAt, dif_pos c, Job.partySlot, e]; exact congrArg _ (Fin.ext (Nat.mod_eq_of_lt c).symm)
  cases hk : J.C.hd.kind with
  | keygen =>
    have e : J.entry i = .keygen := by rw [Job.entry, hk]
    have c := place_old ok (by show J.C.hd.kind ≠ _; rw [hk]; decide) hi
    exact ⟨old c (F.1 e).1, by rw [e]; simp; omega, by rw [e]; simp, by simp; omega⟩
  | batch =>
    have e : J.entry i = .batch := by rw [Job.entry, hk]
    have c := place_old ok (by show J.C.hd.kind ≠ _; rw [hk]; decide) hi
    exact ⟨old c (F.2.1 e), by rw [e]; simp; omega, by rw [e]; simp, by simp; omega⟩
  | reshare =>
    by_cases c : 128 ≤ i.val
    · have e : J.entry i = .join := by rw [Job.entry, hk]; exact if_pos c
      have G := F.2.2.2 e
      refine ⟨?_, by rw [e]; simp [c], by rw [e]; simp; omega, ⟨fun _ => c, fun _ => ⟨rfl, G.2.1.symm⟩⟩⟩
      rw [partyAt, dif_neg (by omega), Job.partySlot, G.2.1]
      exact congrArg _ (Fin.ext (by show i.val - 128 = i.val % 128; omega))
    · have e : J.entry i = .leave := by rw [Job.entry, hk]; exact if_neg c
      have G := F.2.2.1 e
      refine ⟨old (by omega) G.1, by rw [e]; simp; omega, by rw [e]; simp; omega, ⟨fun x => ?_, fun x => absurd x c⟩⟩
      have : ((J.own i : Num) : Nat) = J.C.hd.newDesc := x.2
      omega
theorem hello_congr {U : Setup} {p hd name per seed ek dk hedge old} {eks eks' : Place → Bytes} {i : Place}
    (hi : (if decide (E2E.Head.kind hd = .reshare ∧ p.1 = hd.newDesc) = true then newId p.2 else oldId p.2) = i)
    (H : ∀ j ∈ keyPlaces (U.par hd) i, eks j = eks' j) :
    hello o U p hd name per seed ek dk hedge eks old = hello o U p hd name per seed ek dk hedge eks' old := by
  unfold hello
  dsimp only
  rw [hi, List.map_congr_left (g := fun j => (j, (encI (eks' j) _).1, bytesOf (encI (eks' j) _).2)) fun j hj => by rw [H j hj]]
theorem keyAt_eq (S : Set O W h o J) {i : Place} (hi : i ∈ ((setup W h).par J.C.hd).places) :
    ∀ j ∈ keyPlaces ((setup W h).par J.C.hd) i,
      keyAt (J.entry i) (J.keys O (128 ≤ i.val)) (J.keys O (i.val < 128)) j = (Kem.keyGen (J.C.kem j)).1 := by
  intro j hj
  obtain ⟨-, f2, f3, -⟩ := partySlot_facts S hi
  have ok := S.2.1.1.1
  rw [← keys_at (O := O) S.2.1 j, keyAt]
  have key : (J.entry i = .leave → 128 ≤ j.val) ∧ (J.entry i ≠ .leave → i.val < 128 → j.val < 128) := by
    unfold keyPlaces at hj
    cases hk : J.C.hd.kind with
    | keygen =>
      have k' : ((setup W h).par J.C.hd).kind = .keygen := hk
      rw [k'] at hj
      exact ⟨fun e => (by have := (f3.1 e).1; rw [hk] at this; cases this), fun _ _ => ok.S_old j (List.mem_filter.1 hj).1⟩
    | batch =>
      have k' : ((setup W h).par J.C.hd).kind = .batch := hk
      rw [k'] at hj; cases hj
    | reshare =>
      have k' : ((setup W h).par J.C.hd).kind = .reshare := hk
      rw [k'] at hj
      refine ⟨fun e => ?_, fun e c => absurd (f3.2 ⟨hk, c⟩) e⟩
      have c := (f3.1 e).2
      have N := (ok.N_ok k').2.2.1
      have m : i ∈ ((setup W h).par J.C.hd).S := (List.mem_append.1 hi).elim id fun x => by have := N i x; omega
      dsimp only at hj
      rw [if_pos m] at hj; exact N j hj
  by_cases l : J.entry i = .leave
  · have c := (f3.1 l).2; have := key.1 l
    rw [if_neg fun x => x.2 l, decide_eq_true c, decide_eq_true this]
  · by_cases c : 128 ≤ i.val
    · by_cases d : 128 ≤ j.val
      · rw [if_pos ⟨⟨fun _ => d, fun _ => f2.2 c⟩, l⟩, decide_eq_true c, decide_eq_true d]
      · rw [if_neg fun x => d (x.1.1 (f2.2 c)), decide_eq_false d, decide_eq_false (by omega : ¬ i.val < 128)]
    · have d : ¬ 128 ≤ j.val := by have := key.2 l (by omega); omega
      rw [if_pos ⟨⟨fun x => absurd (f2.1 x) c, fun x => absurd x d⟩, l⟩, decide_eq_false c, decide_eq_false d]
theorem tie_start (S : Set O W h o J) {i : Place} (hi : i ∈ ((setup W h).par J.C.hd).places) :
    Tie W (setup W h) o J i (J.start O W i) (J.C.start o (setup W h) i).2 (J.C.start o (setup W h) i).1 none := by
  obtain ⟨f1, f2, f3, f4⟩ := partySlot_facts S hi
  obtain ⟨hO, so, bi, room, F⟩ := S
  obtain ⟨g1, g2, g3, g4⟩ := F i hi
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 g2
  obtain ⟨k1, k2, k3⟩ := so.2.2.1 i
  have ke := keys_at (O := O) so i
  have oc : ∀ nw j, Octs 1184 (J.keys O nw j) := fun nw j => by obtain ⟨s, e⟩ := keys_gen (O := O) so nw j; rw [e]; exact octs_ek
  have bc : IsBytes (bytesOf (J.C.seed i) ++ le 8 (J.C.per i)) := fun y hy => (List.mem_append.1 hy).elim
    (fun z => by obtain ⟨n, -, rfl⟩ := List.mem_map.1 z; exact Fin.isLt _) (le_lt _ _ y)
  have A := repJ.start W h O o hO (J.own i) (J.other i) (Fin.ofNat 128 i.val) (J.entry i) (J.C.kem i) (J.C.hedge i) (J.keys O (128 ≤ i.val))
    (J.keys O (i.val < 128)) (J.C.file i) x J.a J.b J.inp _ g1 k1 k2 ke (fun j _ => oc _ j) (fun j _ => oc _ j) g3 hx bi bc
  have eb : (if J.entry i = .leave then comDescrOf W (J.other i) (J.keys O (i.val < 128)) else comDescrOf W (J.own i) (J.keys O (128 ≤ i.val))) =
      if J.entry i = .leave then comDescrOf W J.new (J.keys O true) else comDescrOf W (J.own i) (J.keys O (128 ≤ i.val)) := by
    split
    next l => have c := (f3.1 l).2; rw [decide_eq_true c, Job.other, if_neg (by omega)]
    · rfl
  have me : (if J.entry i = .join then newId (Fin.ofNat 128 i.val) else oldId (Fin.ofNat 128 i.val)) = i := by
    split
    next l => exact new_of (f2.1 l)
    next l => exact old_of (by have := mt f2.2 l; omega)
  have me' : (if decide (J.C.hd.kind = .reshare ∧ (J.partySlot i).1 = J.C.hd.newDesc) = true then newId (J.partySlot i).2 else oldId (J.partySlot i).2) = i := by
    by_cases c : 128 ≤ i.val
    · rw [if_pos (decide_eq_true (f4.2 c))]; exact new_of c
    · rw [if_neg fun x => c (f4.1 (of_decide_eq_true x))]; exact old_of (by omega)
  have ly := length_bytesOf (J.C.seed i)
  dsimp only at A
  rw [eb] at A
  have g4' : taskOf (J.entry i) (Fin.ofNat 128 i.val).val (J.own i) (J.other i) (W (J.own i)) (W (J.other i)) (J.C.file i) J.inp
    (bound o (if J.entry i = .leave then comDescrOf W J.new (J.keys O true) else comDescrOf W (J.own i) (J.keys O (128 ≤ i.val)))) = some (J.C.hd, J.C.name) := g4
  rw [g4'] at A
  dsimp only at A
  rw [me, if_pos ⟨by rw [List.length_append, ly, length_le], room.1, fun j hj => by
    rw [keyAt_eq ⟨hO, so, bi, room, F⟩ hi j hj]
    exact decide_eq_true ⟨Kem.check_keyGen _, fun b => room.2 ⟨i, hi, j, hj, b⟩⟩⟩,
    List.drop_left' ly, num_le, Nat.mod_eq_of_lt (by omega), yAt_bytes] at A
  have ke' : J.keys O (128 ≤ i.val) (Fin.ofNat 128 i.val).val = (Kem.keyGen (J.C.kem i)).1 := ke
  rw [ke'] at A
  have eh : hello o (setup W h) ((J.own i : Num), Fin.ofNat 128 i.val) J.C.hd J.C.name (J.C.per i) (J.C.seed i) (Kem.keyGen (J.C.kem i)).1
      (Kem.keyGen (J.C.kem i)).2 (J.C.hedge i) (keyAt (J.entry i) (J.keys O (128 ≤ i.val)) (J.keys O (i.val < 128))) (J.C.file i) =
      J.C.start o (setup W h) i := by
    rw [Crew.start, f1]
    exact hello_congr me' (keyAt_eq ⟨hO, so, bi, room, F⟩ hi)
  rw [eh] at A
  have s := start_facts o (setup W h) J.C i
  have := tie_of (J := J) (i := i) (x := { store := (.replicate J.a 0, .replicate J.b 0) }) (fl := none) A trivial rfl (fun _ e => by cases e)
    s.1 s.2.1 (s.2.2.trans f1)
  rw [Job.start, hx, made_eq so]
  exact this
theorem tie_run (S : Set O W h o J) (n : Nat) : let U := setup W h; let c := J.run O W o U n; let s := session o U J.C n
    c.2 = s.rs ∧ ∀ i ∈ (U.par J.C.hd).places, Tie W U o J i (c.1 i) (s.P i) (s.out i) (s.file i) := by
  induction n with
  | zero =>
    intro U c s
    have e1 : c = (J.start O W, {}) := by unfold c Job.run; rfl
    have e2 : s = ⟨fun i => (J.C.start o U i).2, fun i => (J.C.start o U i).1, fun _ => none, {}⟩ := by unfold s session; rfl
    rw [e1, e2]
    exact ⟨rfl, fun i hi => tie_start S hi⟩
  | succ n ih =>
    intro U c s
    obtain ⟨i1, i2⟩ := ih
    have C := coordinator_congr o U J.C.hd J.C.name (salt := J.C.salt) (n + 1) (session o U J.C n).rs
      (b := fun i => ((J.run O W o U n).1 i).out) (b' := fun i => outOf ((session o U J.C n).out i)) fun i hi => (i2 i hi).out
    have B := coordinator_bytes o U J.C.hd J.C.name (n + 1) (session o U J.C n).rs S.2.1.2.2.2
      (b := fun i => ((J.run O W o U n).1 i).out) fun i hi => (i2 i hi).bytes
    unfold c s
    rw [Job.run, session]
    dsimp only
    rw [i1]
    refine ⟨C.1, fun j hj => ?_⟩
    have T := i2 j hj
    by_cases g : (if n = 0 then j ∈ (U.par J.C.hd).places else Hears (U.par J.C.hd) (n + 1) j)
    · rw [if_pos g, if_pos g, ← C.2 j hj]
      exact T.act S.1 (by split <;> simp) (B j) (fun _ x => by cases x)
    · rw [if_neg g, if_neg g]
      exact ⟨T.rep, T.clean, rfl, fun _ x => (by cases x), T.file, T.ok, fun _ _ _ _ x => (by cases x), T.seeded, T.party⟩
theorem followsC : FollowsC := fun _ _ _ _ _ n S => ⟨(tie_run S n).1, fun i hi => let T := (tie_run S n).2 i hi; ⟨T.clean, T.out, T.file⟩⟩
/-- What the task says of the head. -/
theorem head_facts (S : Set O W h o J) : (J.C.hd.kind = .keygen → J.C.hd.kh = none ∧ J.C.name = none) ∧
    (J.C.hd.kind = .reshare → J.C.hd.desc ≠ J.C.hd.newDesc) := by
  have ok := S.2.1.1.1
  obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos (l := ((setup W h).par J.C.hd).S) (by have := ok.S_len; omega)
  have hp : i ∈ ((setup W h).par J.C.hd).places := List.mem_append_left _ hi
  have F := task_facts (S.2.2.2.2 i hp).2.2.2
  refine ⟨fun hk => (F.1 (by rw [Job.entry, hk])).2, fun hk => ?_⟩
  have G := F.2.2.1 ((partySlot_facts S hp).2.2.1.2 ⟨hk, ok.S_old i hi⟩)
  omega
/-- One phase, and all phases. -/
theorem tie_phase (hO : Tied O o) {R : Par} (rs : RS) {t : Nat} (ht : t < 256) {I : List Nat} (hI : Shape I) {M : Bytes} (hM : IsBytes M)
    {x : Place → PartyCode} {P : Place → SP} (T : ∀ i ∈ R.S, ∃ a fl, Tie W (setup W h) o J i (x i) (P i) a fl) :
    let c := phaseC O o R rs t I M x; let s := phase o (setup W h) R rs t I M P
    ∀ i ∈ R.S, c.m1 i = s.m1 i ∧ c.m2 i = s.m2 i ∧ c.m3 i = s.m3 i ∧ ∃ a fl, Tie W (setup W h) o J i (c.x i) (s.P i) a fl := by
  intro c s
  have nb : IsBytes ([] : Bytes) := fun _ x => by cases x
  have T1 := fun i hi => (T i hi).elim fun a x => x.elim fun fl y =>
    (⟨_, y.act hO (e := .begin) (by simp) (codeBytes_bytes I) hM⟩ : ∃ fl, Tie W (setup W h) o J i _ _ _ fl)
  have o1 := fun i hi => (T1 i hi).elim fun _ y => And.intro y.out y.bytes
  have C1 := (phase_congr o R rs (t := t) (I := I) M fun i hi => (o1 i hi).1).1
  have T2 := fun i hi => (T1 i hi).elim fun fl y =>
    (⟨_, y.act hO (e := .phase) (by simp) (phase_bytes o R rs M ht hI (fun i hi => (o1 i hi).2) i).1 nb⟩ : ∃ fl, Tie W (setup W h) o J i _ _ _ fl)
  have o2 := fun i hi => (T2 i hi).elim fun _ y => And.intro y.out y.bytes
  have T3 := fun i hi => (T2 i hi).elim fun fl y =>
    (⟨_, y.act hO (e := .phase) (by simp) (phase_bytes o R rs M ht hI (fun i hi => (o2 i hi).2) i).2.1 nb⟩ : ∃ fl, Tie W (setup W h) o J i _ _ _ fl)
  have o3 := fun i hi => (T3 i hi).elim fun _ y => And.intro y.out y.bytes
  have T4 := fun i hi => (T3 i hi).elim fun fl y =>
    (⟨_, y.act hO (e := .free) (by simp) (phase_bytes o R rs M ht hI (fun i hi => (o3 i hi).2) i).2.2 nb⟩ : ∃ fl, Tie W (setup W h) o J i _ _ _ fl)
  have C2 := (phase_congr o R rs (t := t) (I := I) M fun i hi => (o2 i hi).1).1
  have C3 := (phase_congr o R rs (t := t) (I := I) M fun i hi => (o3 i hi).1).1
  have E1 := funext fun j => (C1 j).1
  have E2 := funext fun j => (C2 j).2.1
  have E3 := funext fun j => (C3 j).2.2
  intro i hi
  have a2 := (o2 i hi).1; have a3 := (o3 i hi).1; have a4 := T4 i hi
  unfold c s phaseC phase
  dsimp only
  refine ⟨(o1 i hi).1, ?_, ?_, ?_⟩
  · rw [a2, E1]
  · rw [a3, E2, E1]
  · obtain ⟨fl, y⟩ := a4
    rw [← E1, ← E2, ← E3]
    exact ⟨_, _, y⟩
theorem tie_fold (hO : Tied O o) {R : Par} (rs : RS) : ∀ (l : List (List Nat × Bytes)) (k : Nat) {x : Place → PartyCode} {P : Place → SP},
    k + l.length ≤ 256 → (∀ r ∈ l, Shape r.1 ∧ IsBytes r.2) → (∀ i ∈ R.S, ∃ a fl, Tie W (setup W h) o J i (x i) (P i) a fl) →
    ∀ i ∈ R.S, ∃ a fl, Tie W (setup W h) o J i ((l.zipIdx k).foldl (fun x r => (phaseC O o R rs r.2 r.1.1 r.1.2 x).x) x i)
      ((l.zipIdx k).foldl (fun P r => (phase o (setup W h) R rs r.2 r.1.1 r.1.2 P).P) P i) a fl
  | [], _, _, _, _, _, T => T
  | r :: l, k, x, P, hl, hr, T => by
    rw [List.zipIdx_cons, List.foldl_cons, List.foldl_cons]
    rw [List.length_cons] at hl
    have g := hr r List.mem_cons_self
    exact tie_fold hO rs l (k + 1) (by omega) (fun r x => hr r (List.mem_cons_of_mem _ x))
      fun i hi => (tie_phase hO rs (by omega) g.1 g.2 T i hi).2.2.2
theorem tie_after (S : Set O W h o J) (l : List (List Nat × Bytes)) (hl : l.length ≤ 256) (hr : ∀ r ∈ l, Shape r.1 ∧ IsBytes r.2) :
    ∀ i ∈ ((setup W h).par J.C.hd).S, ∃ a fl, Tie W (setup W h) o J i (J.after O W o (setup W h) l i) (J.C.after o (setup W h) l i) a fl := by
  have T := tie_run S 20
  unfold Job.after Crew.after
  rw [T.1]
  exact tie_fold S.1 _ l 0 (by omega) hr fun i hi => ⟨_, _, T.2 i (List.mem_append_left _ hi)⟩
theorem after_snoc (C : Crew) (o : Ops) (U : Setup) (l : List (List Nat × Bytes)) (I : List Nat) (M : Bytes) :
    C.after o U (l ++ [(I, M)]) = (phase o U (U.par C.hd) (session o U C 20).rs l.length I M (C.after o U l)).P := by
  unfold Crew.after
  rw [List.zipIdx_append, List.foldl_append, Nat.zero_add]; rfl
end Threshold.Moulin.Hon
