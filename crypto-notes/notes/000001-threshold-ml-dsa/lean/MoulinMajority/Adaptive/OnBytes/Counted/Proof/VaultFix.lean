import MoulinMajority.Adaptive.OnBytes.Counted.Proof.VaultIndex
/-! # What a fall fixes under the keys of one link -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Safe
attribute [local instance] Bad.none
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open scoped ENNReal MoulinMajority.Counted.Programs.Safe
variable {G : Setup} (k : Kit G)

abbrev setAt : Cost.Rep (ℕ × Disclosure) := fits (2 ^ 31) (Cost.both cnt fix)
abbrev padAt : Cost.Rep Pad := fits (2 ^ 31) pad
abbrev rowAt (t : Task G) : Cost.Rep (Party G × PairStreams × PairStreams) := Cost.both (within t) arcs
theorem evSet {E v c c' m m' n} {x : Disclosure} (h : Ev E v n cnt c m) (h' : Ev E v x fix c' m') : Ev E v (n, x) setAt (.pair c c') (m + m' + 1) :=
  (h.two h').as (by rintro _ ⟨_, _, rfl, p, q⟩; exact ⟨⟨p, q⟩, by have := p.2; have := fix_size q; simp only [Val.size]; omega⟩)
theorem evAppend {α : Type} {E v c c' m m' k k'} {r : Cost.Rep α} {l l' : List α} (h : Ev E v l (many r k) c m) (h' : Ev E v l' (many r k') c' m') :
    Ev E v (l ++ l') (many r (k + k')) (walk (walk c (.num 0) (.pair .snd (.comp .snd .fst))) c' (.pair .snd (.comp .snd .fst)))
      (m + 1 + k * (5 + k.size + 23) + 16 + m' + k * (5 + k.size + 23) + 16) := inferInstance
/-- The number of peers whose streams the fall of the places S may show. -/
def reach (F : Finset (Party G)) (S : List (Party G)) (l : Link G) : ℕ :=
  (seats l.task).countP fun o => o ≠ l.party ∧ o ∉ F ∧ l.party ∉ F ∧ (l.party ∈ S ∨ o ∈ S)
theorem rows_made : Made (2 ^ 13) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] B (l : Link G) I F S P a u w t, link β l a → l.task = I.1 →
    l.party ∈ seats l.task → rid I u → (∀ j ∈ seats I.1, sized 2 (j ∈ F) (w.get (code j).path)) → shelved B P t → (∀ j, ¬ P.lookup j = none → j ∈ S) →
    Ev E (pair (pair (pair a u) w) t) (l.rows I F P) (many (rowAt l.task) (reach F S l)) c (2 ^ 28 + 2 * π + reach F S l * (2 ^ 32 + 2 ^ 14)) := by
  apply Exists.intro; refine ⟨fun E β π L B l I F S P a u w t ha e hs hu hw ht sub => ?_, ?_⟩
  · have : Has (link β) l a := ⟨ha⟩
    have : Has rid I u := ⟨hu⟩
    have : Has (shelved B) P t := ⟨ht⟩
    have : Has (atSeats l.task (sized 2)) (· ∈ F) w := ⟨e ▸ hw⟩
    let p (o : Party G) : Prop := (o ∉ l.apart ∧ o ∉ F ∧ l.party ∉ F) ∧ ¬ (P.lookup l.party = none ∧ P.lookup o = none)
    have rows : l.rows I F P = (l.others.filter p).filterMap fun o => ((row I P l.party o).or ((row I P o l.party).map .swap)).map (o, ·) := by
      rw [Link.rows, List.filterMap_filter, List.filterMap_filter]
      refine List.filterMap_congr fun o _ => ?_
      by_cases g : P.lookup l.party = none ∧ P.lookup o = none
      · simp [p, row, g]
      · simp only [decide_eq_true_eq, show p o ↔ _ from and_iff_left g]; rfl
    have few : (l.others.filter p).length ≤ reach F S l := by
      rw [← List.countP_eq_length_filter, show l.others = (seats l.task).erase l.party from rfl, (nodup_seats (link_seat ha).1).erase_eq_filter, List.countP_filter]
      refine List.countP_mono_left fun o _ g => ?_
      have := sub o; have := sub l.party
      simp only [p, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at g ⊢; tauto
    have O := evOthers k (E := E) (v := pair (pair (pair a u) w) t) Ev.want hs
    have (z : Cost.Held (within l.task)) : Ev E (pair (pair (pair (pair a u) w) t) z.w) (p z.a) (sized 2) _ _ :=
      have : Has seat z.a z.w := ⟨z.ok.1⟩
      have := evAt (E := E) (v := pair (pair (pair (pair a u) w) t) z.w) (f := (· ∈ F)) (r := sized 2) (b := 257) Ev.want Ev.want z.ok.2
      have := evAt (E := E) (v := pair (pair (pair (pair a u) w) t) z.w) (f := (· ∈ F)) (r := sized 2) (b := 257) Ev.want Ev.want hs
      have := evShelved (E := E) (v := pair (pair (pair (pair a u) w) t) z.w) (B := B) (P := P) (j := z.a) Ev.want Ev.want
      have := evShelved (E := E) (v := pair (pair (pair (pair a u) w) t) z.w) (B := B) (P := P) (j := l.party) Ev.want Ev.want
      Ev.want (e := (z.a ∉ l.apart ∧ z.a ∉ F ∧ l.party ∉ F) ∧ ¬ (P.lookup l.party = none ∧ P.lookup z.a = none))
    have O' := (Ev.want (E := E) (v := pair (pair (pair a u) w) t) (e := l.others.filter p) (r := many (within l.task) 255)).fewer few
    have R {v i j c c' m m'} (h : Ev E (pair (pair (pair (pair a u) w) t) v) i seat c m) (h' : Ev E (pair (pair (pair (pair a u) w) t) v) j seat c' m')
        (g : j ∈ seats l.task) : Ev E (pair (pair (pair (pair a u) w) t) v) (row I P i j) (maybe arcs) _ _ :=
      ((((Ev.want (e := P)).two (Ev.want (e := I))).two h).two h').comp (by
        rintro _ ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, p₁, p₂⟩, p₃⟩, p₄⟩; exact row_made.spec G E B I P i j _ _ _ _ p₁ p₂ p₃ p₄ (e ▸ g))
    have K := O'.revKeep (s := rowAt l.task) (f := fun o => ((row I P l.party o).or ((row I P o l.party).map .swap)).map (o, ·)) fun z =>
      Ev.caseOption (r' := maybe (rowAt l.task)) (fun x => (x.or ((row I P z.a l.party).map Prod.swap)).map (z.a, ·)) (R Ev.want (ev_snd z.ok.1) z.ok.2)
        (Ev.caseOption (r' := maybe (rowAt l.task)) (fun x : Option _ => (x.map Prod.swap).map (z.a, ·)) (R (ev_snd z.ok.1) Ev.want hs) evNone fun x =>
          ⟨pair (num 1) (pair z.w (pair x.w.snd x.w.fst)), _, (rfl : run E (.pair (.num 1) (.pair (.comp .snd .fst)
            (.pair (.comp .snd .snd) (.comp .fst .snd)))) _ = _), ⟨rfl, z.ok, ⟨x.ok.1.2, x.ok.1.1⟩, by
              have := x.ok.1.1.2; have := x.ok.1.2.2; change x.w.snd.size + x.w.fst.size + 1 ≤ _; omega⟩, le_rfl⟩)
        fun x => ⟨pair (num 1) (pair z.w x.w), _, (rfl : run E (.pair (.num 1) (.pair (.comp .snd .fst) .snd)) _ = _), ⟨rfl, z.ok, x.ok⟩, le_rfl⟩
    have K' := K.revAppend (Cost.evNil (k := 0))
    rw [List.reverse_reverse, List.append_nil, ← rows] at K'
    have : (reach F S l).size ≤ 9 := Nat.size_le.2 (List.countP_le_length.trans_lt (by
      have := others_le (link_seat ha).1 hs; rw [List.length_erase_of_mem hs] at this; omega))
    have := Nat.mul_le_mul_left (reach F S l) this
    exact K'.le (by norm_num [wd_eq, size_lit]; ring_nf at *; omega)
  · exact Sized.out.trans (by decide +kernel)
def sets (l : Link G) (y : Party G × PairStreams × PairStreams) : List (ℕ × Disclosure) :=
  if y.1 ∈ l.task.partners l.party then (l.told l.party y.1 y.2.1 ++ l.told y.1 l.party y.2.2).map (l.runs y.1, ·) else []
theorem sets_made : Made (2 ^ 16) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (l : Link G) y a u, link β l a → rowAt l.task y u →
    Ev E (pair a u) (sets l y) (many setAt 152) c (57300000000 + 614 * π) := by
  apply Exists.intro; refine ⟨fun E β π L l y a u ha hu => ?_, ?_⟩
  · have : Has (link β) l a := ⟨ha⟩
    have : Has (Cost.both seat (Cost.both arc arc)) y u := ⟨⟨hu.1.1, hu.2.1⟩⟩
    apply Ev.le
    · apply evIte inferInstance; swap; · exact fun _ => Cost.evNil
      intro _
      have := evTold k (E := E) (β := β) (l := l) (i := l.party) (j := y.1) (x := y.2.1) (v := pair a u) Ev.want Ev.want Ev.want Ev.want
      have := evTold k (E := E) (β := β) (l := l) (i := y.1) (j := l.party) (x := y.2.2) (v := pair a u) Ev.want Ev.want Ev.want Ev.want
      have (z : Cost.Held fix) := evSet (E := E) (v := pair (pair a u) z.w) (n := l.runs y.1) Ev.want (ev_snd z.ok)
      exact Ev.want (r := many setAt (76 + 76))
    · norm_num [wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
def pads (l : Link G) (o a b : Party G) (x : PairStreams) : List Pad :=
  [false, true].map fun h => (l.keys o, [l.sid, l.task.part a, l.task.part b], h, part x (.online, h))
theorem pads_made : Made (2 ^ 15) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (l : Link G) o i j x a y u w z, link β l a → within l.task o y →
    seat i u → seat j w → arc x z → Ev E (pair (pair (pair (pair a y) u) w) z) (pads l o i j x) (many padAt 2) c (760000000 + 12 * π) := by
  apply Exists.intro; refine ⟨fun E β π L l o i j x a y u w z ha hy hu hw hz => ?_, ?_⟩
  · have : Has (link β) l a := ⟨ha⟩
    have : Has seat o y := ⟨hy.1⟩
    have : Has seat i u := ⟨hu⟩
    have : Has seat j w := ⟨hw⟩
    have : Ev E (pair (pair (pair (pair a y) u) w) z) [false, true] (many (sized 2) 2) (.pair (.num 0) (.pair (.num 1) (.num 0))) 6 :=
      ⟨_, _, rfl, many.cons ⟨rfl, by decide⟩ (many.cons ⟨rfl, by decide⟩ (many_nil.2 rfl)), le_rfl⟩
    have (h : Cost.Held (sized 2 : Cost.Rep Bool)) : Ev E (pair (pair (pair (pair (pair a y) u) w) z) h.w)
        (l.keys o, [l.sid, l.task.part i, l.task.part j], h.a, part x (.online, h.a)) padAt _ _ :=
      ((evAt (b := 257) Ev.want Ev.want hy.2).two ((evLe (b := 2 ^ 12) (evCons (a := 514) Ev.want (evCons (a := 18) Ev.want
        (evCons (a := 18) Ev.want evNil)))).two ((ev_snd h.ok).two ((evAfter (part_made.spec E x (.online, h.a) z (pair (code Use.online) h.w) hz
          ⟨by rw [h.ok.1]; rfl, by rw [h.ok.1]; exact Small.out (Use.online, h.a)⟩)
          (c' := .pair (.comp .snd .fst) (.pair (quote (code Use.online)) .snd)) rfl).two evEnd)))).as (by
        rintro _ ⟨_, _, rfl, p₁, _, _, rfl, p₂, _, _, rfl, ⟨rfl, p₃⟩, _, _, rfl, p₄, rfl⟩
        exact ⟨⟨_, _, _, rfl, p₁, p₂, p₄, part_lt x (.online, h.a)⟩, by
          have := p₁.2; have := p₂.2; have := p₄.2; norm_num [Val.size] at *; omega⟩)
    unfold pads
    exact Ev.le Ev.want (by norm_num [wd_eq, size_lit]; omega)
  · exact Sized.out.trans (by decide +kernel)
def own (l : Link G) (y : OnBytes.Held G) : List (ℕ × Disclosure) :=
  (if l.ditherSalt = [] then [] else l.seeds.zipIdx.map fun x => (x.1, .dither (l.dither x.2) l.task.roundingRow (y.dither l.first x.2))) ++
    (l.wide.bind fun x => l.runBelow.getRight?.map fun e => (x, .wide (y.wide e))).toList
theorem own_made : Made (2 ^ 14) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] B (l : Link G) y a u, link β l a → heldAt B true l.party y u →
    Ev E (pair a u) (own l y) (many setAt 65) c (2 ^ 27 + 192 * π) := by
  apply Exists.intro; refine ⟨fun E β π L B l y a u ha hu => ?_, ?_⟩
  · have : Has (link β) l a := ⟨ha⟩
    have : Has (fun _ w => w = u) () u := ⟨rfl⟩
    have K {γ : Type} [Zero γ] {r : Cost.Rep γ} {f e v c c' c₀ c₁ m m' m₀ m₁} (i j : ℕ) (h : byRank r l.party f (place i u) (place j u))
        (U : Ev E v () (fun _ w => w = u) c₀ m₀) (hl : Ev E v l.party seat c₁ m₁) (he : Ev E v e cnt c m) (hz : Ev E v 0 r c' m') : Ev E v (f e) r _ _ :=
      (((((U.place (y := ()) (r' := fun _ w => w = place i u) i fun _ e => e ▸ rfl).two
        (U.place (y := ()) (r' := fun _ w => w = place j u) j fun _ e => e ▸ rfl)).two hl).two he).two hz).comp (by
          rintro _ ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, p₁⟩, p₂⟩, p₃⟩; exact rank_made.spec G γ E r _ f e _ _ _ _ _ h p₁ p₂ p₃)
    have W : Ev E (pair a u) (l.wide.bind fun x => l.runBelow.getRight?.map fun e => (x, Disclosure.wide (y.wide e))).toList (many setAt 1) _ _ :=
      Ev.caseOption (r := cnt) (fun o => (o.bind fun x => l.runBelow.getRight?.map fun e => (x, Disclosure.wide (y.wide e))).toList) Ev.want Cost.evNil
        fun x => Ev.caseSum (r := cnt) (s := cnt) (fun o => (o.getRight?.map fun e => (x.a, Disclosure.wide (y.wide e))).toList) Ev.want
          (fun _ => Cost.evNil) fun e => ((evSet (x := .wide (y.wide e.a)) Ev.want (((evTag 2).two (K 5 2 (hu.2 rfl).2.2 Ev.want Ev.want (ev_snd e.ok) evBlank)).as
            (r' := fix) (by rintro _ ⟨_, _, rfl, rfl, p⟩; exact ⟨rfl, p⟩))).two evEnd).as (by
              rintro _ ⟨_, _, rfl, p, rfl⟩; exact many.cons p (many_nil.2 rfl))
    apply Ev.le
    · apply evAppend (k := 64) (h' := W)
      apply evIte (Ev.test (p := l.ditherSalt.length = 0) inferInstance (by simp)) fun _ => Cost.evNil
      intro _
      apply (K 4 1 (hu.2 rfl).2.1 Ev.want Ev.want (Ev.want (e := l.first)) (evDiths fun _ _ => noPair_made.spec E _)).keep
      intro t ht
      have : Has diths (y.dither l.first) t := ⟨ht⟩
      have len : l.seeds.length ≤ 64 := (Ev.want (E := E) (v := a) (e := l.seeds) (r := many cnt 64)).long
      have Z := (Ev.want (E := E) (v := pair (pair a u) t) (e := l.seeds.zip (List.range l.seeds.length))
        (r := many (Cost.both cnt (sized (wd 64))) 64)).as (r' := many (Cost.both cnt (upto 63)) 64) fun _ p => (many_imp p fun x hx _ q =>
          ⟨q.1, q.2.1, by have := List.mem_range.1 (List.of_mem_zip hx).2; omega⟩).le p.1
      have (z : Cost.Held (Cost.both cnt (upto 63))) : Ev E (pair (pair (pair a u) t) z.w)
          (z.a.1, Disclosure.dither (l.dither z.a.2) l.task.roundingRow (y.dither l.first z.a.2)) setAt _ _ :=
        evSet Ev.want (((evTell (evDither k Ev.want evCode) Ev.want (evDith Ev.want Ev.want)).comp (c' := .fst) (m' := 1) fun _ p =>
          let ⟨_, _, e, q, _⟩ := p.split; ⟨_, _, rfl, e ▸ q, le_rfl⟩))
      rw [List.zipIdx_eq_zip_range', ← List.range_eq_range']
      exact Ev.want
    · norm_num [wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Safe
