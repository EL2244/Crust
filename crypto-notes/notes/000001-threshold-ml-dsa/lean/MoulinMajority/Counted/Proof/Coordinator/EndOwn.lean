import MoulinMajority.Counted.Proof.Coordinator.EndArc
import MoulinMajority.Counted.Proof.Programs.SeatHands
open Cost MoulinMajority.ByteBlame MoulinMajority.Counted.Programs
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Cheaters.Ending
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open MoulinMajority.ByteBlame (Parts)
open MoulinMajority.Counted.Programs.Safe (exLe exMap exMapM exAs exSeq exPure exBind evLooks looks evPair evAt evDiths noPair_made size_lit evBoth)
variable {G : Setup} {E : Library} {v w : Val} {c c' : Code} {m m' β : ℕ} {l : Link G} {t : Task G} {i : Party G}

instance {x : ByteBlame.View G} [h : Ev E v x view c m] : Ev E v x.common (sized (2 ^ 28)) (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ p => ⟨_, _, rfl, p.1, le_rfl⟩
instance {x : ByteBlame.View G} [h : Ev E v x view c m] : Ev E v x.own (table (withDefault [] (sized (2 ^ 28)))) (.comp .snd c) (m + 1 + 1) :=
  h.comp fun _ p => ⟨_, _, rfl, p.2, le_rfl⟩
theorem evReseat (h : Ev E v l (hlOn β t) c m) (h' : Ev E v i (seatIn t) c' m') :
    Ev E v { l with party := i } (hl β) (.pair c' (.comp .snd c)) (m' + (m + 1 + 1) + 1) :=
  (h'.two (h.comp (r' := fun _ u => ∃ w, hlOn β t l w ∧ u = w.snd) (e' := ()) fun w p => ⟨_, _, rfl, ⟨w, p, rfl⟩, le_rfl⟩)).as (by
    rintro _ ⟨_, _, rfl, p, w, q, rfl⟩
    exact ⟨⟨⟨p.1, q.1.1.1.2⟩, .inl (q.2 ▸ p.2), q.1.1.2.2⟩, q.1.2⟩)
theorem batch_seats (h : Batch l) : seats l.task = l.task.partyList := by
  obtain ⟨S, key, K, e⟩ := h; rw [e]; simp [seats, Task.receiverList, Task.receivers]
theorem partners_le [Fair G] (h : hl β l w) (i : Party G) : (l.task.partners i).length ≤ 128 := by
  have := card_old (hl_ok h); have := length_dealers (hl_ok h); have e := batch_seats h.2.1
  refine List.length_erase_le.trans ?_
  split_ifs
  · rw [show l.task.partyList ++ l.task.receiverList = _ from e]; simpa [Task.partyList]
  · assumption
theorem evPartners [Fair G] (p : hl β l w) (h : Ev E v (l.task.partners i) (many seat 256) c m) :
    Ev E v (l.task.partners i) (many (seatIn l.task) 128) c m :=
  h.as fun _ g => (olds_in (many_mem g) fun _ => partners_sub).le (partners_le p i)
abbrev showing (t : Task G) : _root_.Cost.Rep (List Bytes × (Party G → Bytes)) := _root_.Cost.both (many short 64) (atSeats t short)
theorem evKey {f : Party G → Bytes} (h : Ev E v f (atSeats t short) c m) (h' : Ev E v i (seatIn t) c' m') :
    Ev E v (f i) short (ap .get c c') (m + m' + 1 + 2 * 257 + 1) := let ⟨_, _, _, p, _⟩ := h'.out; evAt h (h'.as fun _ p => p.1) p.2
variable (k : Kit G)

abbrev reply (β : ℕ) : _root_.Cost.Rep (Link G × Bytes × Bytes) := _root_.Cost.both (hl β) (_root_.Cost.both (sized (2 ^ 28)) (sized (2 ^ 28)))
def cutOr (x : Link G × Bytes × Bytes) : Cut G := (x.1.cut x.2.1 x.2.2).getD ⟨[], []⟩
theorem cutOr_makes : Makes k (2 ^ 19 + 2 ^ 17) (reply (G := G)) cutOr (fun _ x => Wire.such Wire.cutRep (Wire.Loose x.1.task)) cutFee := by
  apply Exists.intro; refine ⟨fun E β π _ x w p => ?_, ?_⟩
  · have A := (Wire.cut_made k).spec E β π (2 ^ 28) x w (by norm_num) ⟨p.1.1, p.2⟩
    have B : Ev E w (cutOr x) (Wire.such Wire.cutRep (Wire.Loose x.1.task)) _ _ :=
      Ev.caseOption (·.getD (⟨[], []⟩ : Cut G)) A ⟨_, 1, (rfl : run E (.num 0) _ = _), ⟨⟨many_nil.2 rfl, many_nil.2 rfl⟩,
        fun _ _ e => by simp [Cut.listed] at e, by simp⟩, le_rfl⟩ fun z => ev_snd ⟨z.ok.1, z.ok.2.loose⟩
    exact B.le (by norm_num [Poly.pure]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem took_makes : Makes k (2 ^ 21) (reply (G := G)) (fun x => x.1.received (cutOr x)) (fun _ _ => Programs.sides (mostly vals)) tookFee := by
  apply Exists.intro; refine ⟨fun E β π _ x w p => ?_, ?_⟩
  · apply Ev.le
    · apply ((cutOr_makes k).call (ev_id p)).keep
      intro u q
      dsimp only
      generalize cutOr x = y at q ⊢
      have : Has (reply β) x w := ⟨p⟩
      have : Has Wire.cutRep y u := ⟨q.1⟩
      have C (b : Bool) {c m} (h : Ev E (pair w u) b (sized 2) c m) := (Wire.handedE_makes k).call (β := β) (x := (x.1, y, b))
        (Wire.evSuch q.2 (evBoth (Ev.want (r := Wire.wl β)) (evBoth Ev.want h)))
      exact ((C false Ev.want).two (C true Ev.want)).as fun _ ⟨_, _, e, g, g'⟩ => e ▸ ⟨g, g', rfl⟩
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem packed_makes : Makes k (2 ^ 21) (fun β => Wire.such (reply (G := G) β) fun x => ¬ x.1.task.slots = 0) (fun x => x.1.received (cutOr x))
    (fun _ _ => Programs.sides (mostly vals)) packedFee := by
  apply Exists.intro; refine ⟨fun E β π _ x w p => ?_, ?_⟩
  · apply Ev.le
    · apply ((cutOr_makes k).call (ev_id p.1)).keep
      intro u q
      dsimp only
      generalize cutOr x = y at q ⊢
      have : Has (reply β) x w := ⟨p.1⟩
      have : Has Wire.cutRep y u := ⟨q.1⟩
      have C : Ev E (pair w u) (x.1.received y false) (mostly vals) _ _ := Wire.evEq (Wire.handed_packed p.2 _)
        (evMostly (l := []) (ρ := seat) (c' := .id) (m' := 0) evNil nofun (Ev.into' inferInstance) (fun _ _ => rfl) le_rfl)
      have D : Ev E (pair w u) (x.1.received y true) (mostly vals) _ _ := Wire.evEq (Wire.handed_packed p.2 _)
        (evMostly (l := []) (ρ := seat) (c' := .id) (m' := 0) evNil nofun (Ev.into' inferInstance) (fun _ _ => rfl) le_rfl)
      exact (C.two D).as fun _ ⟨_, _, e, g, g'⟩ => e ▸ ⟨g, g', rfl⟩
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
omit k in
theorem plain_fold (e : t.slots = 0) (i : Party G) : ∀ (h : ByteBlame.RoundLog G) (n : ℕ) x, 2 ≤ n →
    (h.zipIdx n).foldl (fun x y => t.receives y.2 x (took i y.1)) x = x
  | [], _, _, _ => rfl
  | y :: h, n, x, g => by
    rw [List.zipIdx_cons, List.foldl_cons, plain_fold e i h _ _ (by omega), Task.receives, if_pos e, if_neg (by omega)]
omit k in
theorem handedTo_plain (e : t.slots = 0) (i : Party G) (h : ByteBlame.RoundLog G) :
    handedTo h t i = h[1]?.elim 0 fun y => t.receives 1 0 (took i y) := by
  rcases h with _ | ⟨y, _ | ⟨z, h⟩⟩
  · rfl
  · simp [handedTo, Task.receives, e]
  · simp only [handedTo, List.zipIdx_cons, List.foldl_cons, plain_fold e i h _ _ le_rfl]; simp [Task.receives, e]
theorem evHands {π} [Lends E G k β π] {n x y c₁ c₂ c₃ m₁ m₂ m₃} (h : Ev E v t task c m) (h₁ : Ev E v n (upto 128) c₁ m₁)
    (h₂ : Ev E v x (handedAt t) c₂ m₂) (h₃ : Ev E v y (Programs.sides (mostly vals)) c₃ m₃) : Ev E v (t.receives n x y) (handedAt t)
      (.comp (hands_made G).code (.pair (.pair c c₁) (.pair c₂ c₃))) (m + m₁ + 1 + (m₂ + m₃ + 1) + 1 + (371 * 2 ^ 30 + 2 ^ 20 + 4 * π) + 1) :=
  ((h.two h₁).two (h₂.two h₃)).comp (by
    rintro _ ⟨_, _, rfl, ⟨_, _, rfl, g₁, g₂⟩, _, _, rfl, g₃, g₄⟩
    exact (hands_made G).spec k E β π t _ _ _ _ _ _ _ g₁ g₂ g₃ g₄)
omit k in
theorem reply_made : Made 200 fun g => ∀ (G : Setup) E β (t : Task G) (y : Flight G) i u w,
    _root_.Cost.both (hlOn β t) (_root_.Cost.both (msgs t) (_root_.Cost.both view (common β))) y u → seatIn t i w →
    Ev E (pair u w) ({ y.1 with party := i }, y.2.2.1.common, y.2.2.1.own i) (reply β) g 600 := by
  apply Exists.intro; refine ⟨fun G E β t y i u w p q => ?_, ?_⟩
  · have : Has _ y u := ⟨p⟩
    have : Has _ i w := ⟨q⟩
    have A := evReseat (E := E) (v := pair u w) (l := y.1) (i := i) (t := t) (β := β) Ev.want Ev.want
    have B : Ev E (pair u w) (y.2.2.1.own i) (sized (2 ^ 28)) _ _ := Safe.evCode
    exact (evBoth A (evBoth (Ev.want (e := y.2.2.1.common) (r := sized (2 ^ 28))) B)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
omit k in
theorem evReply {y : Flight G} (h : Ev E v y (_root_.Cost.both (hlOn β t) (_root_.Cost.both (msgs t) (_root_.Cost.both view (common β)))) c m) (h' : Ev E v i (seatIn t) c' m') :
    Ev E v ({ y.1 with party := i }, y.2.2.1.common, y.2.2.1.own i) (reply β) (.comp reply_made.code (.pair c c')) (m + m' + 1 + 600 + 1) :=
  (h.two h').comp fun _ ⟨u, w, e, p, q⟩ => e ▸ reply_made.spec G E β t y i u w p q
abbrev once (π : ℕ) : ℕ := tookFee.a + 2 ^ 39 + (tookFee.p + 4) * π
abbrev perReply (π : ℕ) : ℕ := packedFee.a + 2 ^ 39 + (packedFee.p + 4) * π
theorem handedTo_made : Made (2 ^ 22 + 2 ^ 20) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (t : Task G) (x : ByteBlame.RoundLog G × Party G) u w,
    task t u → _root_.Cost.both (past β t) (seatIn t) x w → Ev E (pair u w) (handedTo x.1 t x.2) (handedAt t) c (once π + x.1.length * perReply π) := by
  apply Exists.intro; refine ⟨fun E β π _ t x u w g p => ?_, ?_⟩
  · have : Has _ x w := ⟨p⟩
    have : Has _ t u := ⟨g⟩
    have L : x.1.length ≤ 32 := p.1.1
    have S : x.1.length.size ≤ 6 := (Nat.size_le_size L).trans (by decide)
    have Z : fits (2 ^ 39) (atSeats t vals) 0 (num 0) := ⟨fun _ _ => by rw [get_zero]; exact Blank.out (r := vals) (x := 0), by decide⟩
    have Z (v) : Ev E v 0 (handedAt t) (.pair (.num 0) (.num 0)) 3 := ⟨_, 3, rfl, ⟨Z, Z, rfl⟩, le_rfl⟩
    refine' ((Ev.wantCode (e := t.slots = 0)).branch (m' := once π - 2 ^ 8) (m'' := 2 ^ 15 + x.1.length * perReply π) (fun _ => test_zero)
      (fun e => ?_) fun e => ?_).le ?_
    · rw [handedTo_plain e]
      refine (evOr (inferInstance : Ev E (pair u w) x.1[1]? _ _ _) (Z _) fun z => evHands k Ev.want ⟨_, 2, (rfl : run E (.num 1) _ = _),
        ⟨rfl, by decide⟩, le_rfl⟩ (Z _) ((took_makes k).call (evReply (ev_snd z.ok) Ev.want))).le ?_
      norm_num [Poly.pure, once, wd_eq, size_lit]; omega
    · have A := (Ev.want (E := E) (v := pair u w) (e := x.1.zipIdx)
        (r := many (_root_.Cost.both (_root_.Cost.both (hlOn β t) (_root_.Cost.both (msgs t) (_root_.Cost.both view (common β)))) (sized (wd 32))) 32)).fewer (b := x.1.length) (by simp)
      have B := A.foldl (f := fun a y => t.receives y.2 a (took x.2 y.1)) (x := 0) (handedAt t) (m'' := perReply π - 64) (Z _) fun z => by
        have N := (Ev.want (E := E) (v := pair (pair u w) z.w) (e := z.a.2.2) (r := sized (wd 32))).upto (N := 128)
          ((lt_of_size (d := 6) (z.ok.2.2.1 ▸ z.ok.2.2.2.trans (by decide +kernel))).le.trans (by decide))
        have R := evReply (E := E) (v := pair (pair u w) z.w) (β := β) (y := z.a.2.1) (i := x.2) (t := t) Ev.want Ev.want
        have F := (packed_makes k).call (Wire.evSuch (fun g => e ((congrArg Task.slots z.ok.2.1.1.2).symm.trans g)) R)
        have H := evHands k (Ev.want (e := t)) N (Ev.want (e := z.a.1)) F
        exact H.le (by norm_num [Poly.pure, perReply]; omega)
      have := Nat.mul_le_mul_left x.1.length
        (show 9 + (perReply π - 64) + 1 + x.1.length.size + 23 ≤ perReply π by norm_num [perReply]; omega)
      exact B.le (by norm_num [wd_eq, size_lit] at *; omega)
    · generalize x.1.length * perReply π = a; norm_num [once, wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem arcAt_on (key : Bytes) (a b : Party G) : arcAt l key a b = arcOn (key, .ofNat _ (l.task.number a), .ofNat _ (l.task.number b)) := by
  simp only [arcAt, arcOn, oneAt, oneOn, Link.streamId]
theorem arcAt_runs : Runs k (2 ^ 15) (fun β => _root_.Cost.both (hl (G := G) β) (_root_.Cost.both short (_root_.Cost.both seat seat)))
    (fun x => arcAt x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _ _ => arc) ⟨624 * 2 ^ 30, 0, 0, 4, 0, 42, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ δ φ x w p => ?_, ?_⟩
  · have : Has _ x w := ⟨p⟩
    apply exLe
    · apply exAs _ (arcAt_on ..)
      have A (j : Party G) {c m} (h : Ev E w (x.1.task.number j) (upto 256) c m) : Ev E w (Fin.ofNat (2 ^ 16) (x.1.task.number j)) (sized 18) c m :=
        (h.as (r' := sized 18) fun _ g => sized_le (by decide +kernel) (upto_sized g)).fin (Nat.mod_eq_of_lt (h.most.trans_lt (by decide)))
      have B := evBoth (Ev.want (e := x.2.1) (r := short)) ((evPair (A x.2.2.1 Ev.want) (A x.2.2.2 Ev.want)).within (b := 40) (by decide))
      exact (arcOn_runs k).call B
    · exact Programs.paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem evArcs {y : List (Party G × PairStreams × PairStreams)} {D} (h : Ev E v y (looks D arcs) c m) :
    Ev E v (fun j => (y.lookup j).getD 0) (atSeats t arcs) c m := h.as fun w p j _ => by
  have := p.2 j
  rcases e : y.lookup j with _ | z <;> rw [e] at this
  · rw [show w.get _ = _ from this]; exact Blank.out (x := 0)
  · exact this
theorem ownOn_runs : Runs k (2 ^ 18) (onLink (G := G) fun _ t => _root_.Cost.both (handedAt t) (_root_.Cost.both (seatIn t) (showing t)))
    (fun x => ownOn x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 x.2.1) (fun _ x => own x.1.task) ⟨157 * 2 ^ 40, 0, 0, 2118, 0, 11264, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ δ φ x w p => ?_, ?_⟩
  · have : Has (_root_.Cost.both (hl β) (_root_.Cost.both (handedAt x.1.task) (_root_.Cost.both (seatIn x.1.task) (showing x.1.task)))) x w := ⟨p⟩
    have arcAt' {v c m} (key a b) (h : Ev E v (x.1, key, a, b) (_root_.Cost.both (hl β) (_root_.Cost.both short (_root_.Cost.both (seatIn x.1.task) (seatIn x.1.task)))) c m) :=
      (arcAt_runs k).call (δ := δ) (φ := φ) (x := (x.1, key, a, b)) (h.as fun _ g => ⟨g.1, g.2.1, g.2.2.1.1, g.2.2.2.1⟩)
    apply exLe
    · apply exBind (r := many (_root_.Cost.both seat arcs) 128)
      · apply exMapM (evPartners p.1 Ev.want)
        intro j
        have (v c m) [h : Var v x (_root_.Cost.both (hl β) (_root_.Cost.both (handedAt x.1.task) (_root_.Cost.both (seatIn x.1.task) (showing x.1.task)))) c m] (c' m')
          [h' : Var v j.a (seatIn x.1.task) c' m'] := evKey (E := E) (v := v) (f := x.2.2.2.2) (i := j.a) (t := x.1.task) Ev.want Ev.want
        apply exSeq (arcAt' _ _ _ Ev.want) fun _ => arcAt' _ _ _ Ev.want
        intro a b
        refine evBoth Ev.want (((Ev.want (e := a.a) (r := arc)).two (ev_snd b.ok)).as ?_)
        rintro _ ⟨_, _, rfl, g, g'⟩
        exact ⟨⟨g, g'⟩, by have := g.2; have := g'.2; simp only [Val.size]; omega⟩
      intro y
      apply exBind (r := many (pairs 70) 64)
      · apply exMapM (r := _root_.Cost.both short (sized (wd 64))) Ev.want
        exact fun z => (dithers_runs k).call (x := (x.1, x.2.2.1, z.a.2, z.a.1))
          (evBoth Ev.want (evBoth Ev.want (evBoth Safe.evCode Ev.want)))
      intro d
      have := noPair_made.spec E
      have A := evArcs (t := x.1.task) (evLooks (E := E) (v := pair (pair w y.w) d.w) (l := y.a) (b := 257) (r := arcs) (n := 128) Ev.want)
      have B : Ev E (pair (pair w y.w) d.w) x.2.1 (handedAt x.1.task) _ _ := Ev.want
      have C := evDiths (E := E) (v := pair (pair w y.w) d.w) (d := (d.a.getD · 0)) fun i _ => Ev.want (e := d.a.getD i.a 0)
      exact exPure ((A.two (B.two (C.two evEnd))).as (by rintro _ ⟨_, _, rfl, a, _, _, rfl, b, _, _, rfl, c, rfl⟩; exact ⟨_, _, _, rfl, a, b, c⟩))
    · exact Programs.paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Cheaters.Ending
