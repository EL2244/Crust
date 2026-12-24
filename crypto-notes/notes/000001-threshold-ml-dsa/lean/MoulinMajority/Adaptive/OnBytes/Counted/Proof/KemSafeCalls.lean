import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemSafeAdd
/-! # The calls of the safe that read the first blocks of streams -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Solver.Safes
attribute [local instance] Bad.none
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Adaptive.OnBytes.Code.Safe
open Relay (listOf block)
open scoped ENNReal
variable {G : Setup} {α : Type} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' c'' : Code} {a b j m m' m'' p β π : ℕ} {s : St G} {φ : Fees} {z : Bool}

/-! ## Calls below -/
abbrev cellCode (x : Bool) (t : ℕ) (c : Code) : Code := .comp .ask (.pair (.num 1) (.pair (.num (cond x 1 0)) (.pair (.num t) c)))
theorem exPub {f : Fun} {y : α} [Data α] (h : Ev E v y (sized a) c m) (e : code y = code f) (l : a + 2 ≤ cond z (2 ^ 15) (big β + 2 ^ 13)) :
    Cost.Ex E δ (low β G φ z) v (Safe.pub f) ((low β G φ z).reply (.inr (.inl f))) (cellCode z 0 c) (m + a + cond z φ.sec φ.ora + 20) :=
  exLe (asked (J := low β G φ z) (x := .inr (.inl f)) (s := a + 8) (f := cond z φ.sec φ.ora)
    (evPair (ev_num 1 2) (evPair (ev_num (cond z 1 0) 2 (by cases z <;> decide)) (evPair (ev_num 0 1) h))) fun _ p => by
      have q : (code f).size ≤ a := h.fact fun _ q => e ▸ q.1 ▸ q.2
      refine ⟨⟨code (z, UniformCell.pub f), congrArg _ (p.1.trans ?_), rfl, ?_⟩, p.2.trans (by omega), by cases z <;> exact le_rfl⟩
      · cases z <;> exact congrArg (fun u => pair _ (pair _ (pair _ u))) e
      · change 1 + (code f).size + 1 ≤ _; cases z <;> simp only [cond, if_true, Bool.false_eq_true, if_false] at l ⊢ <;> omega) (by omega)
theorem exG {x : String} {l : List Bytes} (h : Ev E v x MoulinMajority.Counted.Programs.named c m) (h' : Ev E v (encode l) (sized a) c' m') (e : a + 2 ^ 10 ≤ cond z (2 ^ 15) (big β + 2 ^ 13)) :
    Cost.Ex E δ (low β G φ z) v (Safe.gAt x l) (cond z stream heads) (cellCode z 0 (.pair (.num 1) (.pair (.comp Relay.label_made.code c) c')))
      (m + m' + a + cond z φ.sec φ.ora + 1500) :=
  (exPub (f := .g (label x) (encode l)) (evPair (ev_num 1 2) (evPair (evLabel h) h')) rfl (by omega)).mono (by cases z <;> exact fun _ _ => id) (by omega)
theorem exPrf {x : String} {key : Bytes} {l : List Bytes} (h₀ : Ev E v key (sized 520) c'' m'') (h : Ev E v x MoulinMajority.Counted.Programs.named c m)
    (h' : Ev E v (encode l) (sized a) c' m') (e : a + 2 ^ 10 ≤ cond z (2 ^ 15) (big β + 2 ^ 13)) : Cost.Ex E δ (low β G φ z) v (Safe.prfAt key x l)
      (cond z stream heads) (cellCode z 0 (.pair (.num 2) (.pair c'' (.pair (.comp Relay.label_made.code c) c')))) (m'' + m + m' + a + cond z φ.sec φ.ora + 2100) :=
  (exPub (f := .prf key (label x) (encode l)) (evPair (ev_num 2 3) (evPair h₀ (evPair (evLabel h) h'))) rfl (by omega)).mono
    (by cases z <;> exact fun _ _ => id) (by omega)
theorem exRing {x : RingCall G} {y : α} [Data α] (h : Ev E v y (sized a) c m) (e : ringCall β (z, x) (code y)) (e' : (code y).fst ≠ num 0) :
    Cost.Ex E δ (low β G φ z) v (Safe.ringed x) (ringReply (z, x)) (.comp .ask (.pair (.num 0) c)) (m + a + cond z φ.sec φ.move + 8) :=
  exLe (asked (J := low β G φ z) (x := .inl x) (s := a + 2) (f := cond z φ.sec φ.move) (evPair (ev_num 0 1) h) fun _ p =>
    ⟨⟨_, congrArg _ p.1, _, rfl, e, by simpa using e'⟩, p.2.trans (by omega), by cases z <;> exact le_rfl⟩) (by omega)
theorem long_eq : long β false = big β + 2 ^ 12 := rfl
theorem exTheirs {g : Party G} {ct y : Bytes} (h : Ev E v g seat c m) (h' : Ev E v ct (sized (2 ^ 14)) c' m') (h'' : Ev E v y (sized (big β + 2 ^ 12)) c'' m'') :
    Cost.Ex E δ (low β G φ false) v (Safe.ringed (.theirs g ct y)) heads (.comp .ask (.pair (.num 0) (.pair (.num 4) (.pair c (.pair c' (.pair c'' (.num 0)))))))
      (m + m' + m'' + big β + φ.move + 2 ^ 15) :=
  exLe (exRing (x := .theirs g ct y) (evPair (ev_num 4 4) (evPair h (evPair h' (evPair h'' (ev_num 0 1)))))
    ⟨_, _, rfl, h'.fact fun _ q => q.1 ▸ q, h''.fact fun _ q => q.1 ▸ q, rfl⟩ (by simp [code, Val.fst])) (by simp only [cond]; omega)
theorem encLong {k : Kit G} [L : Lends E G k β π] {l : List Bytes} (h : Ev E v l (sized (big β)) c m) (e : l.length ≤ 8) :
    Ev E v (encode l) (sized (big β + 2 ^ 12)) (.comp (MoulinMajority.Counted.Programs.encodeFew_made 3).code c) (m + 12 * big β + 2 ^ 21) :=
  MoulinMajority.Counted.Programs.Ev.encodeEight (h.as fun _ p => ⟨p, e⟩) (by have := L.large; unfold big; omega)

/-! ## The state -/
theorem evAny {x : α} : Ev E v x any (.num 0) 1 := ⟨_, _, rfl, trivial, le_rfl⟩
abbrev ev_held (s : St G) (j p : ℕ) [h : Ev E v s (held β j p) c m] : Ev E v s (held β j p) c m := h
instance [h : Ev E v s (held β j p) c m] : Ev E v s.1.pairs shelf (getCode 2 c) (m + 23) := get2 h
instance [h : Ev E v s (held β j p) c m] : Ev E v s.1.names shelf (getCode 4 c) (m + 23) := get4 h
theorem same {i : ℕ} (s : St G) [h : Ev E v s (held β j p) c m] : Ev E v s.1 (beside β j (p + i) s.2) c m :=
  h.as fun _ q => q.mono le_rfl (Nat.le_add_right ..) q.2.1.cap
theorem more {i : ℕ} {y : Safe G} {D} (h : Ev E v (y, D) (held β j (p + i)) c m) (e : i ≤ 3 := by decide) : Ev E v y (beside β j (p + 3) D) c m :=
  h.as fun _ q => q.mono le_rfl (by omega) q.2.1.cap
theorem ev_noted [Fair G] {x : ℕ ⊕ Bytes} (n : ℕ) (h : Ev E v s (held β j p) c m) (h' : Ev E v x item c' m') (e : width x = n) (big : 2 ^ 20 ≤ β)
    (l : s.1.sources.length < j) (o : 32 ≤ n ∧ n ≤ 64 := by decide) :
    Ev E v (noted x s.1, s.2) (held β j (p + 2)) (.comp noted_made.code (.pair c (.pair c' (.num n)))) (m + m' + β + 5220) :=
  have := Nat.size_le.2 (show n < 2 ^ 7 by omega)
  (h.via (h'.two (ev_num n 8 (by omega))) fun _ _ q ⟨_, _, e₀, q₁, q₂⟩ =>
    e₀ ▸ noted_made.spec G E β j p s x _ _ _ big q q₁ ⟨e ▸ q₂.1, by omega⟩ (by omega) l).le (by omega)
theorem next_eq (n : ℕ) (x : Safe G) : x.next false n = (fun y => (y, (roomed n x).note n (.inr y))) <$> fresh n := by
  rw [Safe.next, room_eq]; rfl
theorem exNext [Fair G] [Flips E] (n : ℕ) (h : Ev E v s (held β j p) c m) (big : 2 ^ 20 ≤ β) (l : s.1.sources.length < j) (o : 32 ≤ n ∧ n ≤ 64 := by decide) :
    Cost.Ex E δ (low β G φ z) v (s.1.next false n) (Cost.both (ofLength n) fun y w => held β j (p + 2) (y, s.2) w ∧ y.kems = s.1.kems ∧ y.names = s.1.names)
      (.comp (.pair .snd (.comp noted_made.code (.pair (.comp c .fst) (.pair (.pair (.num 1) .snd) (.num n))))) (.pair .id (bytes_fixed n).code))
      (m + β + 9000) := by
  have : wd n ≤ 8 := by rw [wd_eq]; exact Nat.succ_le_succ (Nat.size_le.2 (by omega))
  refine exLe (exAs _ (next_eq n s.1) (exMap (exFresh n) fun y => evBoth (ev_snd y.ok) ((ev_noted n h.inRound (x := .inr y.a)
    ((ev_snd y.ok).tag 1 fun _ q => ⟨rfl, sized_le (by omega) q.1⟩) y.ok.2 big l o).as fun _ q => ?_))) (by simp only [Nat.size_one]; omega)
  have e := noted_same (.inr y.a) s.1
  rw [noted, show width (.inr y.a) = n from y.ok.2] at q e
  exact ⟨q, e.1, e.2.1⟩
theorem addName [Fair G] {x o} (h : Ev E v s (held β j p) c m) (h' : Ev E v x (sized 520) c' m') (h'' : Ev E v o (maybe seat) c'' m'') (l : s.1.names.length < j) :
    Ev E v ({ s.1 with names := s.1.names ++ [x], namesOf := s.1.namesOf ++ [o] }, s.2) (held β j (p + 1)) (.comp name_made.code (.pair c (.pair c' c'')))
      (m + m' + m'' + 2403) := (h.via (h'.two h'') fun _ _ q ⟨_, _, e, q₁, q₂⟩ => e ▸ name_made.spec G E β j p s x o _ _ _ q q₁ q₂ l).le (by omega)

/-! ## The calls -/
variable (k : Kit G)
abbrev fee (π : ℕ) (φ : Fees) : ℕ := 27 * 2 ^ 28 + 2 ^ 24 + 220 * π + 2 * φ.move + φ.ora
theorem hash_made : Made 100 (Does k .hash false fee) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ b j p y v s t hv hs hr => ?_, ?_⟩
  · have : Has (held β j p) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    obtain ⟨u, rfl, hu⟩ : ∃ u, v = pair (num 10) u ∧ sized (big β) y u := ⟨_, tagged hv.1, hv.2⟩
    have : Has (sized (big β)) y u := ⟨hu⟩
    apply exLe
    · apply exMap (exPub (f := .hash y) (evPair (ev_num 0 1) (Ev.want (e := y) (r := sized (big β)))) rfl (by simp only [cond]; omega))
      exact fun z => evBoth ((ev_snd z.ok).as fun _ p => ⟨p, List.length_ofFn⟩) (same s)
    · norm_num [wd_eq, size_lit, fee, big]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem hedge_made : Made 100 (Does k (fun x : Bytes × ℕ => .hedge x.1 x.2) false fee) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ b j p ⟨y, n⟩ v s t hv hs hr => ?_, ?_⟩
  · have : Has (held β j p) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    have g := hs.2.1
    have lt : n < 2 ^ (β - 1) := Nat.size_le.1 (by have : n.size + 1 ≤ β := (sized_num.1 hv.2.2).2; omega)
    apply exLe
    · exact exPure (evBoth evAny (more (i := 0) (ev_done (ev_put 5 (ev_begin ({ s.1 with hedge := (y, n) }, s.2) (ev_snd hs)) (c' := .comp .snd .fst) (m' := 3)
        (x := ()) (r := fun _ u => u = v.snd) ⟨_, _, rfl, rfl, le_rfl⟩ fun _ e => e ▸ ⟨hv.2.1, sized_le (Nat.le_succ β) hv.2.2⟩)
        { g with hedge := lt.trans_le (Nat.le_add_right ..) } hs.2.2.1)))
    · norm_num [wd_eq, size_lit, fee]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem source_made : Made 500 (Does k .source false fee) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ b j p h v s t hv hs hr => ?_, ?_⟩
  · have : Has (held β j p) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    obtain rfl : v = pair (num 12) (code h) := hv
    have : Has seat h (code h) := ⟨seat_sized (E := E) h⟩
    apply exLe
    · exact exPure (evBoth evAny (more (i := 1) ((ev_done (ev_put 6 (ev_begin ({ s.1 with owner := some h }, s.2) (ev_snd hs))
        (ev_some (Ev.want (e := h) (r := seat)))) { hs.2.1 with } hs.2.2.1).comp fun _ q => call_made.spec G E β j p _ _ L.large.1 q hr.2.2.2)))
    · norm_num [wd_eq, size_lit, fee]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem nonce_made : Made 1500 (Does k (fun _ : Unit => .nonce) false fee) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ b j p y v s t hv hs hr => ?_, ?_⟩
  · have : Has (held β j p) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    apply exLe
    · exact (exNext 64 (ev_snd hs) L.large.1 hr.2.2.2).mono (fun _ _ q => ⟨⟨sized_le (by decide) q.1.1, q.1.2⟩, q.2.1.mono le_rfl (Nat.le_succ _) hs.2.1.cap⟩) le_rfl
    · norm_num [wd_eq, size_lit, fee]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem seed_made : Made 2000 (Does k (fun _ : Unit => .seed) false fee) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ b j p y v s t hv hs hr => ?_, ?_⟩
  · have : Has (held β j p) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    apply exLe
    · apply exMap (exNext 64 (ev_snd hs) L.large.1 hr.2.2.2)
      rintro ⟨⟨x, y⟩, u, hx, hy, -, e⟩
      have H : Ev E (pair (pair v t) u) (y, s.2) (held β j (p + 2)) (.comp .snd .snd) 3 := ⟨_, _, rfl, hy, le_rfl⟩
      have N := get4 H
      exact evBoth (Ev.want (e := y.names.length)) ((addName H (c' := .comp .fst .snd) (m' := 3) ⟨_, _, rfl, sized_le (by decide) hx.1, le_rfl⟩ (get6 H)
        (e ▸ hr.2.2.1)).as fun _ => id)
    · norm_num [wd_eq, size_lit, fee]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem encKey_made : Made 2000 (Does k (fun y => .enc (.inr y)) false fee) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ b j p y v s t hv hs hr => ?_, ?_⟩
  · have : Has (held β j p) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    obtain rfl : v = pair (num 15) (pair (num 1) (code y)) := (tagged hv.1).trans (congrArg _ hv.2.1)
    have : Has (sized (2 ^ 14)) y (code y) := ⟨rfl, (le_pair hv.2.2).2⟩
    apply exLe
    · apply exMap (exNext 32 (ev_snd hs) L.large.1 hr.2.2.2)
      rintro ⟨⟨x, s'⟩, u, hx, hy, e, -⟩
      apply Ev.keep (ev_enc (y := y) (x := (x.getD · 0)) (b := 2 ^ 14) Ev.want (Ev.ofList (c := .comp .fst .snd) (m := 3) ⟨_, _, rfl, hx.1, le_rfl⟩
        (List.ext_getElem (by simp [show x.length = 32 from hx.2]) fun i h h' => by rw [List.getElem_ofFn]; exact List.getD_eq_getElem _ _ h')) (by norm_num))
      intro u' hu
      dsimp only
      generalize k.K.enc y (x.getD · 0) = q at hu ⊢
      have : Has (Cost.both (sized (2 ^ 14)) (sized 258)) q u' :=
        ⟨Sub.out (r := Cost.both (sized (2 ^ 14)) (sized (2 ^ 14))) _ _ (Sub.out (r := sized (2 ^ 14)) _ _ hu)⟩
      have H : Ev E (pair (pair (pair (pair (num 15) (pair (num 1) (code y))) t) u) u') (s', s.2) (held β j (p + 2)) (.comp .snd (.comp .snd .fst)) 5 :=
        ⟨_, _, rfl, hy, le_rfl⟩
      exact evBoth (ev_some (evBoth Ev.want (ev_cnt (get0 H) hs.2.1.cap))) (more (i := 2) (addKem H ((evCode (s := 520)).tag 1 fun _ q => ⟨rfl, q⟩) (e ▸ hr.1)))
    · norm_num [wd_eq, size_lit, fee]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem encHost_made : Made 3000 (Does k (fun h => .enc (.inl h)) false fee) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ b j p h v s t hv hs hr => ?_, ?_⟩
  · have : Has (held β j p) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    obtain rfl : v = pair (num 15) (pair (num 0) (code h)) := (tagged hv.1).trans (congrArg _ hv.2.1)
    have : Has seat h (code h) := ⟨seat_sized (E := E) h⟩
    let f (g : Party G) : Sf G (Option (Bytes × ℕ) × Safe G) := Safe.ringed (.enc g h none) >>= fun o => o.elim ((fun y => (none, y.2)) <$> s.1.next false 32)
      fun x => pure (some (x.1, s.1.kems.length), { noted (.inl x.2) s.1 with kems := (noted (.inl x.2) s.1).kems ++ [.inl x.2] })
    apply exLe
    · apply exAs (s.1.owner.elim (pure (none, s.1)) f)
      · refine congrArg (s.1.owner.elim _) (funext fun g => congrArg (Prog.ask _) (funext fun o => ?_))
        rcases o with _ | x; exacts [rfl, by change _ <$> s.1.room false 32 = pure (some (x.1, _), _); rw [room_eq, ← (noted_same (.inl x.2) s.1).1]; rfl]
      apply Relay.exOpt (get6 (ev_snd hs)) (exPure (evBoth evNone (same s)))
      intro g
      apply exBind (exRing (x := .enc g.a h none) (y := ((2 : ℕ), g.a, h, (0 : ℕ))) (a := 530) evCode ⟨rfl, rfl, rfl⟩ (by simp [code, Val.fst]))
      intro o
      apply Relay.exOpt (ev_snd o.ok)
      · apply exMap (exNext 32 (ev_held s j p) L.large.1 hr.2.2.2)
        exact fun y => evBoth evNone (more (i := 2) (c := .comp .snd .snd) (m := 3) ⟨_, _, rfl, y.ok.2.1, le_rfl⟩)
      · intro x
        have X : Ev E _ (Sum.inl x.a.2 : ℕ ⊕ Bytes) item _ _ := (Ev.want (v := pair (pair (pair (pair (pair (num 15) (pair (num 0) (code h))) t) g.w) o.w) x.w)
          (e := x.a.2) (r := cnt)).tag 0 fun _ q => ⟨rfl, q⟩
        exact exPure (evBoth (ev_some (evBoth Ev.want (ev_cnt (get0 (ev_held s j p)) hs.2.1.cap)))
          ((ev_noted 32 (ev_held s j p) X rfl L.large.1 hr.2.2.2).keep fun _ q => more (i := 2) (addKem (ev_snd q) X.inRound ((noted_same _ s.1).1 ▸ hr.1))))
    · norm_num [wd_eq, size_lit, fee]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem pair_made' : Made 9000 (Does k (fun x : Party G × Bytes × ℕ × List Bytes × List Bytes =>
    .pair x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) false fee) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ b j p ⟨h, ct, n, x, y⟩ v s t hv hs hr => ?_, ?_⟩
  · have : Has (held β j p) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    obtain ⟨a, b, c, d, rfl, ha, hb, hc, hd⟩ := hv
    dsimp only [tuple, List.foldr]
    have : Has (sized (2 ^ 14)) ct a := ⟨ha⟩
    have : Has cnt n b := ⟨hb⟩
    have : Has (sized (big β)) x c := ⟨hc.1⟩
    have : Has (sized (big β)) y d := ⟨hd.1⟩
    have : Has seat h (code h) := ⟨seat_sized (E := E) h⟩
    apply exLe
    · apply exBind (r := heads)
      · apply Relay.exKeep (encLong (Ev.want (e := x) (r := sized (big β))) hc.2)
        intro u hu
        have : Has (sized (big β + 2 ^ 12)) (encode x) u := ⟨hu⟩
        rw [List.getD_eq_getElem?_getD]
        apply Relay.exSum (Ev.caseOption (·.getD (.inr [])) (tget (get1 (ev_held s j p)) (Ev.want (e := n) (r := cnt))) (c' := .pair (.num 1) (.num 1)) (m' := 5)
          (r' := item) ⟨_, _, rfl, ⟨rfl, sized_pack.2 ⟨rfl, by decide⟩⟩, by decide⟩ fun z => ev_snd z.ok)
        · exact fun i => exRing (x := .mine i.a (encode x)) (evPair (ev_num 3 3) (evPair (ev_snd i.ok) (evPair (Ev.want (e := encode x) (r := sized (big β + 2 ^ 12))) (ev_num 0 1))))
            ⟨_, _, rfl, i.ok.1 ▸ i.ok, hu.1 ▸ hu, rfl⟩ (by simp [code, Val.fst])
        · exact fun i => exRing (x := .ask i.a (encode x)) (evPair (ev_num 1 2) (evPair (ev_num 0 1) (evPair (ev_snd i.ok) (evPair (Ev.want (e := encode x) (r := sized (big β + 2 ^ 12))) (ev_num 0 1)))))
            ⟨rfl, by have := i.ok.1 ▸ i.ok.2; have := hu.1 ▸ hu.2; rw [long_eq]; omega⟩ (by simp [code, Val.fst])
      intro u
      apply exBind (exTheirs Ev.want Ev.want (encLong (Ev.want (e := y) (r := sized (big β))) hd.2))
      exact fun u' => exPure (evBoth Ev.want (more (i := 1) ((ev_held s j p).via ((evCode (e := xor64 u.a u'.a) (s := 520)).two (ev_some (Ev.want (e := h) (r := seat))))
        fun _ _ q ⟨_, _, e, q₁, q₂⟩ => e ▸ pair_made.spec G E β j p s _ _ _ _ _ q q₁ q₂ hr.2.1)))
    · norm_num [wd_eq, size_lit, fee, big]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem outside_made : Made 4000 (Does k (fun x : Party G × Bytes × List Bytes => .outside x.1 x.2.1 x.2.2) false fee) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ b j p ⟨h, ct, y⟩ v s t hv hs hr => ?_, ?_⟩
  · have : Has (held β j p) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    obtain ⟨a, b, rfl, ha, hb⟩ := hv
    dsimp only [tuple, List.foldr]
    have : Has (sized (2 ^ 14)) ct a := ⟨ha⟩
    have : Has (sized (big β)) y b := ⟨hb.1⟩
    have : Has seat h (code h) := ⟨seat_sized (E := E) h⟩
    apply exLe
    · apply exMap (exTheirs Ev.want Ev.want (encLong (Ev.want (e := y) (r := sized (big β))) hb.2))
      exact fun u => evBoth evCode (same s)
    · norm_num [wd_eq, size_lit, fee, big]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem run_made : Made 4500 (Does k (fun x : ℕ × List Bytes => .run x.1 x.2) false fee) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ b j p ⟨n, y⟩ v s t hv hs hr => ?_, ?_⟩
  · have : Has (held β j p) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    obtain ⟨a, b, rfl, ha, hb⟩ := hv
    dsimp only [tuple, List.foldr]
    have : Has cnt n a := ⟨ha⟩
    have : Has (sized (big β)) y b := ⟨hb.1⟩
    apply exLe
    · apply exMap (r := heads) (exPrf (z := false) Ev.want Ev.want (encLong (Ev.want (e := y) (r := sized (big β))) hb.2) long_le)
      exact fun u => evBoth Ev.want (more (i := 1) (addName (ev_held s j p) evCode (tget (x := n) (get3 (ev_held s j p)) (Ev.want (r := cnt))) hr.2.2.1))
    · norm_num [wd_eq, size_lit, fee, big]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem tag_made : Made 4000 (Does k (fun x : ℕ × List Bytes => .tag x.1 x.2) false fee) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ b j p ⟨n, y⟩ v s t hv hs hr => ?_, ?_⟩
  · have : Has (held β j p) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    obtain ⟨a, b, rfl, ha, hb⟩ := hv
    dsimp only [tuple, List.foldr]
    have : Has cnt n a := ⟨ha⟩
    have : Has (sized (big β)) y b := ⟨hb.1⟩
    apply exLe
    · apply exMap (r := heads) (exPrf (z := false) Ev.want Ev.want (encLong (Ev.want (e := y) (r := sized (big β))) hb.2) long_le)
      exact fun u => evBoth evCode (same s)
    · norm_num [wd_eq, size_lit, fee, big]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem check_made : Made 4000 (Does k (fun x : ℕ × List Bytes × Bytes => .check x.1 x.2.1 x.2.2) false fee) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ b j p ⟨n, y, τ⟩ v s t hv hs hr => ?_, ?_⟩
  · have : Has (held β j p) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := hv
    dsimp only [tuple, List.foldr]
    have : Has cnt n a := ⟨ha⟩
    have : Has (sized (big β)) y b := ⟨hb.1⟩
    have : Has (sized β) τ c := ⟨hc⟩
    apply exLe
    · apply exMap (r := heads) (exPrf (z := false) Ev.want Ev.want (encLong (Ev.want (e := y) (r := sized (big β))) hb.2) long_le)
      exact fun u => evBoth (Ev.bool (p := τ = u.a.read 0 32) Ev.wantCode decide_eq_true_iff) (same s)
    · norm_num [wd_eq, size_lit, fee, big]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem brief_made : Made 5000 (Does k (fun x : ℕ × Bool × List Bytes => .commitHash x.1 x.2.1 x.2.2) false fee) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ b j p ⟨n, key, y⟩ v s t hv hs hr => ?_, ?_⟩
  · have : Has (held β j p) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    obtain ⟨a, b, rfl, ha, hb⟩ := hv
    dsimp only [tuple, List.foldr]
    have : Has cnt n a := ⟨ha⟩
    have : Has (sized (big β)) y b := ⟨hb.1⟩
    have : Has (sized 2) key (code key) := ⟨rfl, Small.out key⟩
    apply exLe
    · apply exMap (r := heads) (exG (z := false) (evIte inferInstance (fun _ => Ev.want) fun _ => Ev.want) (MoulinMajority.Counted.Programs.Ev.encodeCons (encOne Ev.want)
        (encLong (Ev.want (e := y) (r := sized (big β))) hb.2)) longer_le)
      exact fun u => evBoth evCode (same s)
    · norm_num [wd_eq, size_lit, fee, big]; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Solver.Safes
