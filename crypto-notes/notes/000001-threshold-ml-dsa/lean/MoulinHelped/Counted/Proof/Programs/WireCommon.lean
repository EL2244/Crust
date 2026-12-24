import MoulinHelped.Counted.Proof.Programs.SeatTab
import MoulinHelped.Counted.Proof.Programs.WireKeyed
open Cost MoulinMajority MoulinMajority.Check
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Programs.Wire
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' c'' : Code} {a b i j m m' m'' β π : ℕ} {l : Link G} {x : Cut G} {s : Wires G}

theorem evEq {X : Type} {x y : X} {r : _root_.Cost.Rep X} (e : x = y) (h : Ev E v y r c m) : Ev E v x r c m := e ▸ h
instance : Narrow' nonce (2 ^ 21 + 1) := ⟨fun x w h => by
  cases x with
  | inl i => have := size_le_of_lt h.2; rw [h.1]; change 2 + (code i).size + 1 ≤ _; omega
  | inr n => rw [h.1]; exact Nat.succ_le_succ h.2⟩
instance : Blank nonce (.inr 0) := ⟨rfl, by simp⟩
def nonceAt (l : Link G) (x : Cut G) (s : Wires G) (j : Party G) : ℕ ⊕ ℕ :=
  (if l.n = 1 ∧ ¬ j ∈ G.corrupt then mates s.links (j, x.bytes j) else none).elim (.inr (integer (x.bytes j))) fun b => .inl b.2.2
theorem nonces_eq (a : Stream) (y : Bytes) : (l.common x s a y).nonces = nonceAt l x s := by
  funext j; simp only [Link.common, nonceAt, mates, Cut.peerLink]
  split_ifs
  · cases List.find? _ _ <;> rfl
  · rfl
theorem sum_eq (a : Stream) (y : Bytes) : (l.common x s a y).sum =
    (x.cs.find? fun y => (fieldParts y.1.1).1 = 3).elim 0 fun y => unpack (fieldParts y.1.1).2.2.2.1 y.2 := by
  simp only [Link.common]
  rw [find_eq 3 (fun f => (fieldParts f).2.2.2.1) fun f => by cases f <;> rfl]; cases List.find? _ _ <;> rfl
theorem image_eq (a : Stream) (y : Bytes) : (l.common x s a y).word = (x.cs.find? fun y => (fieldParts y.1.1).1 = 10 ∨ (fieldParts y.1.1).1 = 12).elim 0
    fun y => unpack [(decide ((fieldParts y.1.1).1 = 10), (fieldParts y.1.1).2.2.2.2.2.2.1)] y.2 := by
  simp only [Link.common, Cut.find]
  induction x.cs with
  | nil => rfl
  | cons z L ih => obtain ⟨⟨f, s⟩, z⟩ := z; cases f <;> first | rfl | exact ih
instance {n : ℕ} {d : Bool} [h' : Ev E v d (sized a) c' m'] [h : Ev E v n (upto long) c m] :
    Ev E v [(d, n)] form (.pair (.pair c' c) (.num 0)) (m' + m + 3) :=
  have := h'.as (r' := sized 2) fun _ u => ⟨u.1, u.1 ▸ Small.out d⟩
  ((inferInstance : Ev E v [(d, n)] (many (_root_.Cost.both (sized 2) (upto long)) 1) _ _).as fun _ u =>
    ⟨u.le (by simp), by simp, by simpa using h.most⟩).le (by omega)
theorem integer_size (y : Bytes) : (integer y).size ≤ 8 * y.length := integer_eq y ▸ Nat.size_le.2 (body_lt y)
theorem unlisted {t : Task G} (h : Loose t x) {j : Party G} (e : j ∉ t.parties ∪ t.receivers) [Fair G] : x.listed j = none := by
  cases u : x.listed j
  exacts [rfl, (e (mem_seats.1 (h.listed j _ u).1)).elim]
def Brief (f : Party G → Vals) : Prop := ∀ j i, 91181 ≤ i → f j i = 0
theorem count_size : ∀ f : Form, 23 * (f.map (·.2)).sum ≤ 8 * f.size
  | [] => by simp
  | y :: f => by
    have := count_size f
    have : 23 * y.2 ≤ 8 * Form.size [y] := by rw [Byte.size_one, Byte.hi]; unfold width; split_ifs <;> omega
    rw [MoulinHelped.Byte.size_cons y f, List.map_cons, List.sum_cons]; omega
theorem Loose.brief (h : Loose l.task x) (a : Stream) (y : Bytes) : Brief (l.common x s a y).list := fun j i e => by
  change ((x.listed j).elim 0 fun y => unpack (y.1.entry l.task j) y.2) i = 0
  cases u : x.listed j with
  | none => rfl
  | some z =>
    have := count_size (z.1.entry l.task j); have := entry_le (j := j) (h.listed j z u).2.2
    exact Byte.unpack_far _ _ _ (by omega)
variable (k)
theorem nonce_makes : Makes k (2 ^ 12) (fun β => such (_root_.Cost.both (wl (G := G) β) (_root_.Cost.both (cutRep (G := G)) (_root_.Cost.both (mated (G := G) β) (seat (G := G)))))
    fun x => Loose x.1.task x.2.1) (fun x => nonceAt x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _ _ => nonce) ⟨33 * 2 ^ 25, 0, 0, 1, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h.1⟩
    have := h.2.bytes x.2.2.2
    have B : Ev E w (x.2.1.bytes x.2.2.2) (sized (2 ^ 21 + 2)) _ _ := evShort Ev.wantCode (by omega)
    apply Ev.le
    · apply B.keep; intro u hu; have : Has _ _ u := ⟨hu⟩
      apply Ev.caseOption (fun o : Option (List Bytes × (Party G → Bytes × ℕ) × ℕ) => o.elim (Sum.inr (integer (x.2.1.bytes x.2.2.2))) fun b => Sum.inl b.2.2)
        (r := mateRep β) (Ev.into' inferInstance)
      · exact (Ev.wantCode (e := integer (x.2.1.bytes x.2.2.2))).as fun _ g => ⟨g.1, (integer_size _).trans (by omega)⟩
      · exact fun z => (Ev.want (e := z.a.2.2) (r := cnt)).tag 1 fun _ g => ⟨by rw [g.1]; rfl, cnt_lt g⟩
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem common_makes : Makes k (2 ^ 18) (fun β => such (_root_.Cost.both (wl (G := G) β) (_root_.Cost.both (cutRep (G := G)) (_root_.Cost.both (mated (G := G) β)
    (_root_.Cost.both stream (sized (α := Bytes) β))))) fun x => Loose x.1.task x.2.1) (fun x => x.1.common x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (fun β _ => common β) ⟨11 * 2 ^ 40, 0, 0, 407, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h.1⟩
    have := L.large.1
    set r := x.1.common x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 with hr
    have A : Ev E w r.sum vals _ _ := evEq (sum_eq _ _) (Ev.into' inferInstance)
    have B : Ev E w r.word vals _ _ := evEq (image_eq _ _) (Ev.into' inferInstance)
    have C : Ev E w r.list (sparse 0 vals) _ _ := (inferInstance : Ev E w (Byte.listers x.1.task) _ _ _).keep fun u hu =>
      evSparse (S := x.1.task.parties ∪ x.1.task.receivers) (f := fun j => (x.2.1.listed j).elim 0 fun y => unpack (y.1.entry x.1.task j) y.2) inferInstance
      (fun z => evKnown inferInstance Ev.blank fun y e =>
        have D : Ev E (pair (pair (pair w u) z.w) y.w) (Byte.listers x.1.task) (many seat 128) (.comp .snd (.comp .fst .fst)) 5 := ⟨_, _, rfl, hu, le_rfl⟩
        have F := evEq (Byte.entry_eq x.1.task z.a y.a.1) (inferInstance : Ev E (pair (pair (pair w u) z.w) y.w) _ form _ _)
        have := evHefty F (heft_entry (h.2.listed _ _ e).2.2 (let ⟨_, u⟩ := Ev.held F; u.2))
        have : Ev E (pair (pair (pair w u) z.w) y.w) y.a.2 (sized (2 ^ 21 + 2)) _ _ := evShort Ev.wantCode (by have := (h.2.listed _ _ e).2.1; omega)
        inferInstance) fun j e => by rw [unlisted h.2 e]; rfl
    have D : Ev E w r.nonces (sparse (.inr 0) nonce) _ _ := evEq (nonces_eq _ _) <| evSparse (S := x.1.task.parties ∪ x.1.task.receivers) inferInstance
      (fun z => (nonce_makes k).call (x := (x.1, x.2.1, x.2.2.1, z.a)) (evSuch h.2 Ev.want)) fun j e => by
        have : x.2.1.bytes j = [] := by rw [Cut.bytes, unlisted h.2 e]; rfl
        have : mates x.2.2.1.links (j, []) = none := by
          simp only [mates, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq]
          exact fun b m g => h.1.2.2.1.2 b m g.2.symm
        simp [nonceAt, *, integer]
    have F : Ev E w r.sid (sized _) _ _ := Ev.wantCode (e := fun n : Fin 64 => x.1.sid.getD n 0)
    have H : Ev E w (audited x.2.2.2.1 x.1.task.audits (List.range x.1.task.candidates) 0) _ _ _ := inferInstance
    have I : Ev E w r.audited picked _ _ := Ev.want (e := (audited x.2.2.2.1 x.1.task.audits (List.range x.1.task.candidates) 0).1)
    have J : Ev E w r.rows rows _ _ :=
      Ev.want (e := rowsOf x.2.2.2.1 (audited x.2.2.2.1 x.1.task.audits (List.range x.1.task.candidates) 0).2 x.1.task.audits)
    have K : Ev E w r.request (sized 4) (.pair (.num 0) (.num 1)) 4 := ⟨_, _, rfl, ⟨rfl, by decide⟩, le_rfl⟩
    apply Ev.le
    · refine (tupCons A (tupCons B (tupCons C (tupCons D (tupCons F (tupCons I (tupCons J (tupCons K
        (tupCons (x := (x.2.2.2.2, (none : Option Bytes))) (r := _root_.Cost.both (sized β) (sized (2 ^ 21 + 16)))
          (evBoth Ev.want ⟨num 0, 1, (rfl : run E (.num 0) _ = _), ⟨rfl, by decide⟩, le_rfl⟩) (tupCons (x := false) (r := sized 2) Ev.want tupNil)))))))))).as ?_
      rintro _ ⟨_, _, rfl, u0, _, _, rfl, u1, _, _, rfl, u2, _, _, rfl, u3, _, _, rfl, u4, _, _, rfl, u5, _, _, rfl, u6, _, _, rfl, u7,
        _, _, rfl, u8, _, _, rfl, ⟨rfl, -⟩, rfl⟩
      exact ⟨_, _, _, _, _, _, _, _, _, rfl, u0, u1, u2, u3, u4.1, u5, u6, ⟨sized_le (by omega) u7, Nat.zero_le _, nofun,
        show (code ([] : Bytes)).size ≤ β from le_trans (by decide : _ ≤ 2) (by omega)⟩, _, none, (List.append_nil _).symm, u8⟩
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem handed_eq (e : l.task.slots = 0) (b : Bool) (j : Party G) : l.received x b j = if j = l.party then l.last.entry j else (x.ps.find? fun y =>
    y.1.2 = j ∧ ((fieldParts y.1.1).1 = 6 ∨ y.1.1 = .deal b)).elim 0 fun y => unpack (y.1.1.piece l.task).1 y.2 := by
  unfold Link.received; rw [if_neg (not_not.2 e)]; congr 3; funext ⟨⟨f, s⟩, y⟩; cases f <;> simp [fieldParts]
theorem handed_packed (e : ¬ l.task.slots = 0) (b : Bool) : l.received x b = fun _ => (x.ps.find? fun y => (fieldParts y.1.1).1 = 11).elim 0
    fun y => placed l.task l.party (fieldParts y.1.1).2.2.2.2.2.2.1 y.2 b := by
  funext j; unfold Link.received; rw [if_pos e]
  induction x.ps with
  | nil => rfl
  | cons z L ih => obtain ⟨⟨f, s⟩, z⟩ := z; cases f <;> first | rfl | exact ih
theorem Sane.card [Fair G] (h : Sane l) (ok : l.task.Ok) : #(insert l.party (l.task.parties ∪ l.task.receivers)) ≤ 256 := by
  rcases h.1 with e | e
  · rw [insert_eq_of_mem (mem_seats.1 e)]; exact card_seats ok
  · have := card_old ok; have := card_insert_le l.party l.task.parties
    rw [e.2, union_empty]; omega
def pieceOn (D : Form) (n : ℕ) (f : Field G) : Form :=
  if (fieldParts f).1 = 6 then (fieldParts f).2.2.2.1.map fun x => (x.1, ceilDiv x.2 (n + 1)) else D
theorem pieceOn_eq {t : Task G} {f : Field G} {b : Bool} (h : (fieldParts f).1 = 6 ∨ f = .deal b) :
    (f.piece t).1 = pieceOn (dealForm t b) t.f f := by
  rcases h with h | rfl
  · cases f <;> first | rfl | simp [fieldParts] at h
  · rfl
theorem pieceOn_made : Made 400 fun g => ∀ (G : Setup) E (z : Held (_root_.Cost.both (_root_.Cost.both form (upto 63)) (field (G := G)))),
    Ev E z.w (pieceOn z.a.1.1 z.a.1.2 z.a.2) form g (2 ^ 13) := ⟨_, fun G E z => by
  have := call2 (f := fun (g : Form) y => g.map fun x => (x.1, ceilDiv x.2 (y + 1))) (Byte.grouped_made.spec E)
    (inferInstance : Ev E z.w (fieldParts z.a.2).2.2.2.1 _ _ _) (inferInstance : Ev E z.w z.a.1.2 _ _ _)
  unfold pieceOn; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem handed_makes : Makes k (2 ^ 17) (fun β => such (_root_.Cost.both (wl (G := G) β) (_root_.Cost.both (cutRep (G := G)) (sized (α := Bool) 2))) fun x =>
    Loose x.1.task x.2.1 ∧ x.1.task.slots = 0) (fun x => x.1.received x.2.1 x.2.2) (fun _ _ => sparse 0 vals) ⟨23 * 2 ^ 40, 0, 0, 269, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h.1⟩
    apply Ev.le
    · beta_reduce
      apply (Ev.want (e := (dealForm x.1.task x.2.2, x.1.task.f)) (r := _root_.Cost.both form (upto 63))).keep; intro u hu
      refine evSparse (S := insert x.1.party (x.1.task.parties ∪ x.1.task.receivers)) (Ev.insertParty inferInstance Ev.wantCode (h.1.1.2.card (wl.fine h.1.1).ok))
        (fun z => evEq (handed_eq h.2.2 _ _) (Byte.Ev.given (Ev.want (r := sized 2)) (fun _ => Ev.want) (evKnown inferInstance Ev.blank fun y e =>
          have g := (of_decide_eq_true (List.find?_some (p := fun y : (_ × _) × _ => decide (y.1.2 = z.a ∧
            ((fieldParts y.1.1).1 = 6 ∨ y.1.1 = .deal x.2.2))) e)).2
          have := evHefty (evEq (pieceOn_eq g) (call2 (f := fun (D : _ × _) f => pieceOn D.1 D.2 f) (pieceOn_made.spec G E)
            (⟨_, _, rfl, hu, le_rfl⟩ : Ev E (pair (pair (pair w u) z.w) y.w) _ (_root_.Cost.both form (upto 63)) (.comp .snd (.comp .fst .fst)) 5)
            (inferInstance : Ev E _ y.a.1.1 field _ _))) (n := 74) (by
            exact g.elim (fun g => (heft_spread (h.2.1.ps _ (List.mem_of_find?_eq_some e)).2 g).trans (by decide))
              fun g => g ▸ heft_deal (wl.fine h.1.1).ok _)
          inferInstance))) fun j e => ?_
      rw [handed_eq h.2.2, if_neg fun g : j = x.1.party => e (g ▸ mem_insert_self ..), List.find?_eq_none.2 fun y m g => ?_]; · rfl
      exact e (mem_insert_of_mem (mem_seats.1 ((of_decide_eq_true g).1 ▸ (h.2.1.ps y m).1)))
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem spread_made : Made 200 fun g => ∀ (G : Setup) [Fair G] E (f : Party G → Vals) w, sparse 0 vals f w → Ev E w f (mostly vals) g (2 ^ 19) := by
  apply Exists.intro; refine ⟨fun G _ E f w h => ?_, ?_⟩
  · obtain ⟨-, S, p, q, o⟩ := h
    have A : Ev E w S seatSet .fst 1 := ⟨_, _, rfl, p, le_rfl⟩
    refine (evMostly (x := 0) (evSort (h := A)) (fun z _ => evRead (f := f) (c := .comp .snd .fst) (m := 3) ⟨_, _, rfl, q, le_rfl⟩ (ev_snd z.ok))
      Ev.blank (fun j e => o j (by simpa using e)) le_rfl).le (by decide)
  · exact Sized.out.trans (by decide +kernel)
theorem handedE_makes : Makes k (2 ^ 19) (fun β => such (_root_.Cost.both (wl (G := G) β) (_root_.Cost.both (cutRep (G := G)) (sized (α := Bool) 2))) fun x =>
    Loose x.1.task x.2.1) (fun x => x.1.received x.2.1 x.2.2) (fun _ _ => mostly vals) ⟨47 * 2 ^ 39, 0, 0, 269, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h.1⟩
    apply Ev.le
    · beta_reduce
      apply (Ev.wantCode (e := x.1.task.slots = 0)).branch fun _ => test_zero
      · exact fun e => ((handed_makes k).call (x := x) (ev_id ⟨h.1, h.2, e⟩)).comp (spread_made.spec G E _)
      · intro e; rw [handed_packed e]
        exact evMostly (l := []) (ρ := seat) (c' := .id) (m' := 0) evNil nofun (Ev.into' inferInstance) (fun _ _ => rfl) le_rfl
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem evPriv {f : Bool → Party G → Vals} {S : Finset (Party G)} (h : Ev E v (f false) (sparse 0 vals) c m) (h' : Ev E v (f true) (sparse 0 vals) c' m')
    (h'' : Ev E v S seatSet c'' m'') : Ev E v (⟨fun _ => none, f, S⟩ : Private G) priv
      (.pair (.num 0) (.pair (.pair c c') (.pair c'' (.num 0)))) (m + m' + m'' + 6) := by
  refine ((evEnd.two ((h.two h').two (h''.two evEnd))).as ?_).le (by omega)
  rintro _ ⟨_, _, rfl, rfl, _, _, rfl, ⟨_, _, rfl, u, u'⟩, _, _, rfl, u'', rfl⟩
  exact ⟨_, _, _, rfl, ⟨fun _ => by rw [get_zero]; rfl, by decide⟩, ⟨u, u', rfl⟩, u''⟩
theorem evEarly {f : Bool → Party G → Vals} {S : Finset (Party G)} (h : Ev E v (f false) (mostly vals) c m) (h' : Ev E v (f true) (mostly vals) c' m')
    (h'' : Ev E v S seatSet c'' m'') : Ev E v (⟨fun _ => none, f, S⟩ : Private G) privE
      (.pair (.num 0) (.pair (.pair c c') (.pair c'' (.num 0)))) (m + m' + m'' + 6) := by
  refine ((evEnd.two ((h.two h').two (h''.two evEnd))).as ?_).le (by omega)
  rintro _ ⟨_, _, rfl, rfl, _, _, rfl, ⟨_, _, rfl, u, u'⟩, _, _, rfl, u'', rfl⟩
  exact ⟨_, _, _, rfl, ⟨fun _ => by rw [get_zero]; rfl, by decide⟩, ⟨u, u', rfl⟩, u''⟩
instance [h : Ev E v l.runBelow.getRight? (maybe cnt) c m] : Ev E v (l.runBelow.isLeft = true) (sized 2) (.ite c (.num 0) (.num 1)) (m + 3) := by
  refine (h.branch (p := ¬ l.runBelow.isLeft = true) (m' := 1) (m'' := 2) (fun u g => ?_) (fun e => ⟨_, _, rfl, ⟨by simp [code, e], by decide⟩, le_rfl⟩)
    fun e => ⟨_, _, rfl, ⟨by simp [code, not_not.1 e], by decide⟩, le_rfl⟩).le (by simp)
  revert g; cases l.runBelow <;> simp [maybe]
  rintro g - rfl; simp [Val.fst] at g
theorem priv_makes : Makes k (2 ^ 21) (fun β => such (_root_.Cost.both (wl (G := G) β) (_root_.Cost.both (cutRep (G := G)) (seatSet (G := G)))) fun x => Loose x.1.task x.2.1)
    (fun x => (⟨fun _ => none, x.1.received x.2.1, x.2.2⟩ : Private G)) (fun _ x => privAt x.1) ⟨3 * 2 ^ 44, 0, 0, 538, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h.1⟩
    have : Ev E w x.1.runBelow.getRight? (maybe cnt) _ _ := Ev.into' inferInstance
    apply Ev.le
    · beta_reduce; unfold privAt
      apply (Ev.wantCode (e := x.1.runBelow.isLeft = true)).branch fun _ => test_zero
      · intro e; rw [if_pos e]
        exact evEarly ((handedE_makes k).call (x := (x.1, x.2.1, false)) (evSuch h.2 Ev.want))
          ((handedE_makes k).call (x := (x.1, x.2.1, true)) (evSuch h.2 Ev.want)) Ev.want
      · intro e; rw [if_neg e]
        have z := h.1.1.2.2.2 (by simpa using e)
        exact evPriv ((handed_makes k).call (x := (x.1, x.2.1, false)) (evSuch ⟨h.2, z⟩ Ev.want))
          ((handed_makes k).call (x := (x.1, x.2.1, true)) (evSuch ⟨h.2, z⟩ Ev.want)) Ev.want
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Programs.Wire
