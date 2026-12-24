import MoulinHelped.Counted.Proof.Programs.AlgVals
import MoulinHelped.Counted.Proof.Programs.SafeArc
open Cost Moulin MoulinMajority
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinHelped.Counted.Programs.Safe
open Classical Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} (k : Kit G) (ideal : Bool)

def within (t : Task G) : _root_.Cost.Rep (Party G) := fun j w => seat j w ∧ j ∈ seats t
def padOf (s : Prop) [Decidable s] (x y : Drawn) : Vals := fun n => (if s then 1 else -1 : Twin) * (((nth x n : ℕ) : Fp), ((nth y n : ℕ) : Fq))
theorem padOf_eq (s : Prop) [Decidable s] (x y : Drawn) : padOf s x y =
    if s then nth fun n => ((x n : Fp), (y n : Fq)) else -nth fun n => ((x n : Fp), (y n : Fq)) := by
  have e (n : ℕ) : (((nth x n : ℕ) : Fp), ((nth y n : ℕ) : Fq)) = nth (fun n => ((x n : Fp), (y n : Fq))) n := by
    unfold nth; split_ifs
    exacts [rfl, by rw [Nat.cast_zero, Nat.cast_zero]; rfl]
  funext n; unfold padOf; rw [e]; split_ifs
  exacts [one_mul _, neg_one_mul _]
theorem padOf_made : Made 1200 fun c => ∀ E (s : Prop) [Decidable s] x y t u w, sized 2 s t → drawn x u → drawn y w →
    Ev E (pair (pair t u) w) (padOf s x y) (short (2 ^ 21)) c 8600000000 := by
  apply Exists.intro; refine ⟨fun E s _ x y t u w ht hu hw => ?_, ?_⟩
  · have : Has (sized 2) s t := ⟨ht⟩
    have A := evAfter (v := pair (pair t u) w) (cast_made.spec E x y u w hu hw) (c' := .pair (.comp .snd .fst) .snd) rfl
    have B : Ev E (pair (pair t u) w) (nth fun n => ((x n : Fp), (y n : Fq))) (short (2 ^ 21)) _ _ := inferInstance
    rw [padOf_eq]
    apply Ev.le
    · apply B.keep; intro z hz
      generalize (nth fun n => ((x n : Fp), (y n : Fq))) = p at hz ⊢
      have : Has (short (2 ^ 21)) p z := ⟨hz⟩
      exact evIte inferInstance (fun _ => ev_snd hz) fun _ => inferInstance
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
def padSeats (T : Finset (Party G)) (i : Party G) : List (Party G) := ((T.erase i).sort (· ≤ ·)).filter fun j => i ∈ T ∧ (¬ ideal ∨ j ∈ G.corrupt)
theorem padSeats_made : Made (2 ^ 13) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (l : Link G) a, link β l a →
    Ev E a (padSeats ideal l.task.signers l.party) (many (within l.task) 128) c (2 ^ 27 + 386 * π) := by
  apply Exists.intro; refine ⟨fun E β π L l a ha => ?_, ?_⟩
  · have : Has (link β) l a := ⟨ha⟩
    have := (flag_made ideal).spec E
    have A := (Ev.want (E := E) (v := a) (e := (l.task.signers, l.party)) (r := _root_.Cost.both seatSet seat)).once
      (f := fun z => padSeats ideal z.1 z.2) (r' := many seat 256) fun z => by unfold padSeats; exact Ev.want
    have c := (Finset.card_le_card (signers_sub l.task)).trans (card_old (link_seat ha).1)
    refine A.mono (fun _ p => (many_imp p fun x hx _ q => ⟨q, mem_seats.2 (Finset.mem_union_left _ (signers_sub _
      (Finset.mem_of_mem_erase ((Finset.mem_sort _).1 (List.mem_of_mem_filter hx)))))⟩).le ((List.length_filter_le ..).trans ?_))
      (by norm_num [wd_eq, size_lit]; omega)
    rw [Finset.length_sort]; exact Finset.card_erase_le.trans c
  · exact Sized.out.trans (by decide +kernel)
def padParts (l : Link G) (j : Party G) : List Bytes :=
  if l.party < j then [l.digest, l.task.part l.party, l.task.part j] else [l.digest, l.task.part j, l.task.part l.party]
theorem padParts_eq (l : Link G) (j : Party G) : l.digest :: (if l.party < j then [l.party, j] else [j, l.party]).map l.task.part = padParts l j := by
  unfold padParts; split_ifs <;> rfl
theorem pads_made : Made (2 ^ 16 + 2 ^ 14) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ (l : Link G) a, link β l a →
    _root_.Cost.Ex E δ (lowPort G β φ ideal) a (l.pads ideal) vals c (1340000000000 + 1922 * π + 256 * φ.sec) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ l a ha => ?_, ?_⟩
  · have : Has (link β) l a := ⟨ha⟩
    apply exLe
    · apply exAs (List.sum <$> (padSeats ideal l.task.signers l.party).mapM fun j => padOf (l.party < j) <$>
        safely (.onlinePad (l.keys j) (padParts l j) false) <*> safely (.onlinePad (l.keys j) (padParts l j) true))
      · exact congrArg (fun f => List.sum <$> List.mapM f _) (funext fun j => by rw [← padParts_eq]; rfl)
      apply exMap (r := many (short (2 ^ 21)) 128)
      · apply exMapM ((padSeats_made k ideal).spec E β π l a ha)
        intro z
        have : Has seat z.a z.w := ⟨z.ok.1⟩
        have P : Ev E (pair a z.w) (padParts l z.a) (sized (2 ^ 12)) _ _ :=
          evIte (P := l.party < z.a) inferInstance
            (fun _ => evLe (evCons (a := 514) Ev.want (evCons (a := 18) Ev.want (evCons (a := 18) Ev.want evNil))))
            fun _ => evLe (evCons (a := 514) Ev.want (evCons (a := 18) Ev.want (evCons (a := 18) Ev.want evNil)))
        apply exSeq (exLate (evAt (b := 257) Ev.want Ev.want z.ok.2) P (evCode (e := false)))
          fun _ => exLate (evAt (b := 257) Ev.want Ev.want z.ok.2) P.inRound (evCode (e := true))
        intro x y
        refine (((Ev.want (e := l.party < z.a) (r := sized 2)).two (Ev.want (e := x.a) (r := drawn))).two (ev_snd y.ok)).comp (c' := padOf_made.code) (m' := 8600000000) ?_
        rintro _ ⟨_, _, rfl, ⟨_, _, rfl, p, q⟩, r⟩
        exact padOf_made.spec E _ _ _ _ _ _ p q r
      · exact fun z => ev_into
    · norm_num [wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)

def partsOn (l : Link G) (y : Bytes) (j : Party G) : List Bytes :=
  if l.party < j then [y, l.task.part l.party, l.task.part j] else [y, l.task.part j, l.task.part l.party]
theorem signed_eq (l : Link G) (y : Bytes) (j : Party G) : l.signed y j = padOf (l.party < j) <$>
    safely (.onlinePad (l.keys j) (partsOn l y j) false) <*> safely (.onlinePad (l.keys j) (partsOn l y j) true) := by
  have : [y, l.task.part (min l.party j), l.task.part (max l.party j)] = partsOn l y j := by
    unfold partsOn; split_ifs with e
    · rw [min_eq_left e.le, max_eq_right e.le]
    · rw [min_eq_right (not_lt.1 e), max_eq_left (not_lt.1 e)]
  rw [← this]; rfl
theorem signed_made : Made (2 ^ 16 + 2 ^ 12) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ (l : Link G) (y : Bytes) (j : Party G) a b u,
    link β l a → sized 520 y b → within l.task j u →
    _root_.Cost.Ex E δ (lowPort G β φ ideal) (pair (pair a b) u) (l.signed y j) (short (2 ^ 21)) c (8620000000 + 12 * π + 2 * φ.sec) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ l y j a b u ha hb hu => ?_, ?_⟩
  · have : Has (link β) l a := ⟨ha⟩
    have : Has (sized 520) y b := ⟨hb⟩
    have : Has seat j u := ⟨hu.1⟩
    have P : Ev E (pair (pair a b) u) (partsOn l y j) (sized (2 ^ 12)) _ _ :=
      evIte (P := l.party < j) inferInstance
        (fun _ => evLe (evCons (a := 520) Ev.want (evCons (a := 18) Ev.want (evCons (a := 18) Ev.want evNil))))
        fun _ => evLe (evCons (a := 520) Ev.want (evCons (a := 18) Ev.want (evCons (a := 18) Ev.want evNil)))
    rw [signed_eq]
    apply exLe
    · apply exSeq (exLate (evAt (b := 257) Ev.want Ev.want hu.2) P (evCode (e := false)))
        fun _ => exLate (evAt (b := 257) Ev.want Ev.want hu.2) P.inRound (evCode (e := true))
      intro x z
      refine (((Ev.want (e := l.party < j) (r := sized 2)).two (Ev.want (e := x.a) (r := drawn))).two (ev_snd z.ok)).comp (c' := padOf_made.code) (m' := 8600000000) ?_
      rintro _ ⟨_, _, rfl, ⟨_, _, rfl, p, q⟩, r⟩
      exact padOf_made.spec E _ _ _ _ _ _ p q r
    · norm_num [wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem oldSeats_made : Made (2 ^ 13) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (l : Link G) a, link β l a →
    Ev E a ((l.task.parties.erase l.party).sort (· ≤ ·)) (many (within l.task) 128) c (2 ^ 27 + 2 * π) := by
  apply Exists.intro; refine ⟨fun E β π L l a ha => ?_, ?_⟩
  · have : Has (link β) l a := ⟨ha⟩
    have A := (Ev.want (E := E) (v := a) (e := (l.task.parties, l.party)) (r := _root_.Cost.both seatSet seat)).once
      (f := fun z => (z.1.erase z.2).sort (· ≤ ·)) (r' := many seat 256) fun z => Ev.want
    refine A.mono (fun _ p => (many_imp p fun x hx _ q => ⟨q, mem_seats.2 (Finset.mem_union_left _
      (Finset.mem_of_mem_erase ((Finset.mem_sort _).1 hx)))⟩).le ?_) (by norm_num [wd_eq, size_lit]; omega)
    rw [Finset.length_sort]; exact Finset.card_erase_le.trans (card_old (link_seat ha).1)
  · exact Sized.out.trans (by decide +kernel)
theorem repad_made : Made (2 ^ 17 + 2 ^ 15) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ (l : Link G) a b, link β l a → sized 520 l.ctx b →
    _root_.Cost.Ex E δ (lowPort G β φ ideal) (pair a b) (l.repad ideal) vals c (2680000000000 + 3202 * π + 512 * φ.sec) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ l a b ha hb => ?_, ?_⟩
  · have : Has (link β) l a := ⟨ha⟩
    have := (flag_made ideal).spec E
    apply exLe
    · unfold Link.repad
      apply exMap (r := many (short (2 ^ 21)) 128)
      · apply exMapM ((oldSeats_made k).spec E β π l a ha).inRound
        intro z
        have : Has seat z.a z.w := ⟨z.ok.1⟩
        apply exBind ((signed_made k ideal).spec E β π δ φ l l.ctx z.a a b z.w ha hb z.ok)
        intro x
        apply exMap (r := short (2 ^ 21))
        · apply exIte inferInstance
          · intro _
            refine Ex.from (x := ()) (c' := (signed_made k ideal).code) (n' := 8620000000 + 12 * π + 2 * φ.sec) (r := fun _ u => ∃ y, u = pair (pair a y) z.w ∧ sized 520 l.sid y)
              ((((⟨_, _, rfl, rfl, le_rfl⟩ : Ev E (pair (pair (pair a b) z.w) x.w) () (fun _ u => u = a) (.comp .fst (.comp .fst .fst)) 5).two
                (evLe (b := 520) (Ev.want (e := l.sid) (r := sized 514)))).two
                (⟨_, _, rfl, rfl, le_rfl⟩ : Ev E (pair (pair (pair a b) z.w) x.w) () (fun _ u => u = z.w) (.comp .snd .fst) 3)).as ?_) ?_
            · rintro _ ⟨_, _, rfl, ⟨_, y, rfl, rfl, q⟩, rfl⟩; exact ⟨y, rfl, q⟩
            · rintro _ ⟨y, rfl, q⟩; exact (signed_made k ideal).spec E β π δ φ l l.sid z.a a y z.w ha q z.ok
          · exact fun _ => exPure ⟨num 0, 1, (rfl : run E (.num 0) _ = _),
              ⟨⟨fun _ => by rw [get_zero]; exact ⟨⟨rfl, by decide⟩, rfl, by decide⟩, by decide⟩, fun _ _ => rfl⟩, le_rfl⟩
        · intro y
          exact ev_into (e := x.a - y.a)
      · exact fun z => ev_into
    · norm_num [wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Programs.Safe
