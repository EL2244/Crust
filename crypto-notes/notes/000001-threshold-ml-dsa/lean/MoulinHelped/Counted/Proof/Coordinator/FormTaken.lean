import MoulinHelped.Counted.Proof.Coordinator.FormParts
open Cost MoulinHelped.ByteBlame MoulinHelped.Counted.Programs
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Cheaters.Form
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common MoulinHelped.Counted.Programs
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinHelped.ByteBlame (Parts sentForm)
variable {G : Setup} {k : Kit G} {E : Library} {X Y : Type} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β π : ℕ}
  {l : Link G} {t : Task G} {i j : Party G} {f : Field G}
open MoulinHelped.Counted.Programs.Wire (wl)

abbrev appendCode (c c' : Code) : Code := Cost.walk (Cost.walk c (.num 0) (.pair .snd (.comp .snd .fst))) c' (.pair .snd (.comp .snd .fst))
theorem evFlat {L : List X} {r : Cost.Rep X} {g : X → List Y} {r' : Cost.Rep Y} (h : Ev E v L (many r n) c m)
    (h' : ∀ z : Cost.Held r, z.a ∈ L → Ev E (pair v z.w) (g z.a) (many r' s) c' m') :
    Ev E v (L.flatMap g) (many r' (n * s)) (Cost.walk c (.num 0) (appendCode (.comp .snd .fst) (atCell c')))
      (m + 17 + n * (m' + 2 * (n * s) * ((n * s).size + 28) + n.size + 65)) := by
  refine (h.walk (fun d u => many r' (n * s) (d.flatMap g) u ∧ (d.flatMap g).length ≤ d.length * s) (evNil (r := r') (k := n * s))
    (fun _ p => ⟨p, by simp⟩) (m'' := m' + 2 * (n * s) * ((n * s).size + 28) + 42) (fun d y l e u t' p p' => ?_) fun _ p => p.1).le (by ring_nf; omega)
  have A := Ev.soFar (E := E) (v := v) (u := u) p'.1
  have B := (h' ⟨y, u, p⟩ (by simp [e])).atCell (t := t')
  have := B.long; have := p'.2; have := Nat.mul_le_mul_right s (done_lt e h.long)
  dsimp only at B
  refine ((inferInstance : Ev E _ (d.flatMap g ++ g y) _ _ _).as fun _ q => ?_).le (by ring_nf; omega)
  simp only [List.flatMap_append, List.flatMap_singleton, List.length_append, List.length_singleton, Nat.succ_mul] at *
  exact ⟨q.le (by rw [List.length_append]; omega), by omega⟩
def deal (s : ByteBlame.Parts G × List Bytes) (x : Field G × List (Form × ℕ)) : ByteBlame.Parts G × List Bytes :=
  (s.1 ++ [(x.1, s.2.take x.2.length)], s.2.drop x.2.length)
theorem parts_eq (d : Bytes) : ByteBlame.parts l j d = let L := l.fields.map fun f => (f, sentForm l j f)
    (cutBy (L.flatMap (·.2)) d).map fun p => (L.foldl deal ([], p)).1 := by
  simp only [ByteBlame.parts, List.flatMap_map, List.foldl_map, deal]
theorem deal_made : Made (2 ^ 11) fun c => ∀ (G : Setup) E
    (z : Cost.Held (Cost.both (many (Cost.both (field (G := G)) (many padded 129)) 4) (many piece 516))),
    Ev E z.w (z.a.1.foldl deal ([], z.a.2)).1 (many (Cost.both field (many piece 129)) 4) c (2 ^ 20) := by
  apply Exists.intro; refine ⟨fun G E z => ?_, ?_⟩
  · have A : Ev E z.w z.a.1 _ _ _ := inferInstance
    apply Ev.le
    · apply evFst (r' := many piece 516)
      apply A.walk (x := (([] : ByteBlame.Parts G), z.a.2)) (s₀ := Cost.both (many (Cost.both field (many piece 129)) 4) (many piece 516))
        (fun d u => Cost.both (many (Cost.both field (many piece 129)) 4) (many piece 516) (d.foldl deal ([], z.a.2)) u ∧
        (d.foldl deal ([], z.a.2)).1.length = d.length) Ev.want (fun _ p => ⟨p, rfl⟩) ?step fun _ p => p.1
      case step =>
        intro d y l e u t' p p'
        have := done_lt e A.long
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        generalize d.foldl deal _ = o at p' ⊢
        have : Has _ o t' := ⟨p'.1⟩
        have : Has _ y u := ⟨p⟩
        have B := (inferInstance : Ev E (pair (pair z.w t') u) (o.2.take y.2.length) (many _ _) _ _).fewer
          ((List.length_take_le ..).trans p.2.1)
        have C := (inferInstance : Ev E (pair (pair z.w t') u) (o.1 ++ [(y.1, o.2.take y.2.length)]) (many _ _) _ _).fewer
          (b := 4) (by simp [p'.2]; omega)
        exact (ev_pair (C.as (r' := many (Cost.both field (many piece 129)) 4) (Sub.out _))
          (inferInstance : Ev E _ (o.2.drop y.2.length) (many piece 516) _ _)).as fun _ q => ⟨q, by simp [deal, p'.2]⟩
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
variable (G) in
theorem parts_forms : Forms G (2 ^ 20) (onLink (G := G) fun β _ => Cost.both seat (sized (β + 2 ^ 38))) (fun x => ByteBlame.parts x.1 x.2.1 x.2.2)
    (fun _ _ => maybe parted) ⟨2 ^ 44 + 2 ^ 42, 4, 0, 2 ^ 13, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun k E β π _ x w h => ?_, ?_⟩
  · beta_reduce
    have := has_link h
    have A := evMap (inferInstance : Ev E w x.1.fields _ _ _) (g := fun f => (f, sentForm x.1 x.2.1 f)) fun z e =>
      ev_pair (ev_snd z.ok) ((sent_forms G).call (x := (x.1, x.2.1, z.a))
        ((evOn (r := fun _ _ => Cost.both seat field) h.1.2 inferInstance Ev.want).as fun _ u => ⟨u, e⟩))
    apply Ev.mono (r := maybe (many (Cost.both field (many piece 129)) 4))
    · rw [parts_eq]; dsimp only
      apply A.keep; intro u p
      have M : heft ((x.1.fields.map fun f => (f, sentForm x.1 x.2.1 f)).flatMap (·.2)) < 9 * 2 ^ 24 := by
        rw [List.flatMap_map]; exact message_heft (fit_of h.1)
      generalize List.map _ _ = L at p M
      have : Has _ L u := ⟨p⟩
      have := (ev_pair (evFlat (g := (·.2)) (ev_snd (v := w) p) fun z _ => inferInstance) (inferInstance : Ev E (pair w u) x.2.2 _ _ _)).comp
        (e' := cutBy (L.flatMap (·.2)) x.2.2) fun u p => cut_made.spec E (β + 2 ^ 38) (9 * 2 ^ 24) ⟨_, u, p⟩ (by decide) fun e => (e.trans_lt M).le
      have (z : Cost.Held (many piece 516)) := call2 (f := fun L p => (L.foldl deal ([], p)).1) (deal_made.spec G E)
        (inferInstance : Ev E (pair (pair w u) z.w) L _ _ _) (ev_snd z.ok)
      exact Ev.want
    · intro _ u
      rcases e : ByteBlame.parts x.1 x.2.1 x.2.2 with _ | p <;> rw [e] at u
      exacts [u, ⟨u.1, u.2, parts_short e⟩]
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

theorem evFound {ρ : ℕ} {y : Finding G} {d : Code} {o : ℕ} (h : Ev E v y.blamed (seatsOn ρ 128) c m) (h' : Ev E v y.disputes (pairsOn ρ (2 ^ 14)) c' m')
    (h'' : Ev E v y.silent (seatsOn ρ 128) c'' m'') (e : y.silent.Nodup) (g : Ev E v y.misfit (maybe (table vals)) d o) :
    Ev E v y (found ρ) (.pair c (.pair c' (.pair c'' (.pair d (.num 0))))) (m + (m' + (m'' + (o + 1 + 1) + 1) + 1) + 1) :=
  (h.two (h'.two (h''.two (g.two evEnd)))).as <| by
    rintro _ ⟨_, _, rfl, p, _, _, rfl, p', _, _, rfl, p'', _, _, rfl, q, rfl⟩
    exact ⟨_, _, _, _, rfl, p, p', p'', e, q⟩
theorem evSeats {L : List (Party G)} (h : Ev E v L (many seat 128) c m) (ok : t.Ok) (e : L ⊆ t.partyList) : Ev E v L (seatsOn t.committee 128) c m :=
  h.as fun _ u => ⟨many_mono (fun _ _ => sized_le (by decide)) u u.1, fun j g => ok.1 (mem_olds.1 (e g))⟩
theorem noSeats {ρ : ℕ} : Ev E v ([] : List (Party G)) (seatsOn ρ n) (.num 0) 1 := evNil.as fun _ u => ⟨u, nofun⟩
theorem noPairs {ρ : ℕ} : Ev E v ([] : List (Finset (Party G))) (pairsOn ρ n) (.num 0) 1 := evNil.as fun _ u => ⟨u, nofun⟩
instance [Programs.Fair G] [h : Ev E v j (sized a) c m] [h' : Ev E v i (sized b) c' m'] : Ev E v ({j, i} : Finset (Party G)) seatSet
    (.comp insert_made.code (.pair (.comp insert_made.code (.pair (.num 0) c')) c)) (1 + m' + 1 + 2 ^ 20 + 1 + m + 1 + 2 ^ 20 + 1) :=
  (Ev.insertParty (S := ∅) inferInstance h' (by simp)).insertParty h (card_le_two.trans (by decide))
variable {S : List (Party G)}
theorem blamed_eq (h : S.Nodup) (d : Bytes) : complainedOf l j d S =
    S.find? fun i => decide (¬ i = j ∧ (if d.length = 1 then d else []) = le 1 (l.task.number i)) := by
  unfold complainedOf; rw [h.erase_eq_filter, List.find?_filter]; congr 1; funext i
  split_ifs with e
  · simp
  · have : d ≠ le 1 (l.task.number i) := fun q => e (by simp [q, le])
    have q : [] ≠ le 1 (l.task.number i) := by simp [le]
    simp [this, q]
theorem blamed_spec {d : Bytes} (g : S.Nodup) (h : complainedOf l j d S = some i) : i ∈ S ∧ i ≠ j := by
  rw [blamed_eq g] at h
  have := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, (of_decide_eq_true this).1⟩
def distinct : Cost.Rep (List (Party G)) := fun S w => many seat 128 S w ∧ S.Nodup
theorem crew_distinct [Programs.Fair G] (h : crew t S w) : distinct S w := ⟨(Byte.seatList_many (h.1.1.le (h.1.1.1.trans (by decide)))).le h.1.1.1, h.2⟩
variable (G) in
theorem blamed_forms : Forms G (2 ^ 13) (fun β => Cost.both (Cost.both (wl β) distinct) (Cost.both seat (sized (β + 2 ^ 38))))
    (fun x : (Link G × List (Party G)) × Party G × Bytes => complainedOf x.1.1 x.2.1 x.2.2 x.1.2)
    (fun _ _ => maybe seat) ⟨2 ^ 38 + 2 ^ 27, 1, 0, 2 ^ 9, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun k E β π _ x w h => ?_, ?_⟩
  · beta_reduce
    have : Has (Cost.both (Cost.both (wl β) (many seat 128)) (Cost.both seat (sized (β + 2 ^ 38)))) x w := ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩
    have A := Wire.evShort (b := 10) (Ev.wantCode (E := E) (v := w) (e := if x.2.2.length = 1 then x.2.2 else [])) (by split_ifs with e <;> simp [e])
    apply Ev.le
    · apply A.keep; intro u p
      rw [blamed_eq h.1.2.2]
      generalize (if x.2.2.length = 1 then x.2.2 else []) = y at p
      have : Has _ y u := ⟨p⟩
      exact Ev.want
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance [Lends E G k β π] {d : Bytes} [h : Want E v ((l, S), j, d) (Cost.both (Cost.both (wl β) distinct) (Cost.both seat (sized (β + 2 ^ 38)))) c m] :
    Ev E v (complainedOf l j d S) (maybe seat) (.comp (Made.code (blamed_forms G)) c) (m + Poly.pure ⟨2 ^ 38 + 2 ^ 27, 1, 0, 2 ^ 9, 0, 0, 0, 0⟩ β π + 1) :=
  (blamed_forms G).call h.out
def takenBy (l : Link G) (w : Party G → Option Bytes) (ok : Party G → Prop) (S : List (Party G)) : Finding G := ByteBlame.sortMessages l w (fun j _ => ok j) S
theorem taken_eq {y : Party G → Option Bytes} {p : Party G → Bytes → Prop} : ByteBlame.sortMessages l y p S = takenBy l y (fun j => ∃ d ∈ y j, p j d) S := by
  unfold takenBy ByteBlame.sortMessages; congr 2; funext j; cases e : y j <;> simp [e]
variable (G) in
theorem taken_forms : Forms G (2 ^ 15) (onLink (G := G) fun β t => Cost.both (Cost.both (words β t) (crew t)) (atSeats t (sized (α := Prop) 2)))
    (fun x => takenBy x.1 x.2.1.1 x.2.2 x.2.1.2) (fun _ x => found x.1.task.committee) ⟨2 ^ 46 + 2 ^ 36, 2 ^ 8, 0, 2 ^ 18, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun k E β π _ x w h => ?_, ?_⟩
  · beta_reduce
    have : Has (Cost.both (wl β) (Cost.both (Cost.both (words β x.1.task) distinct) (atSeats x.1.task (sized 2)))) x w := ⟨h.1.1, ⟨h.2.1.1, crew_distinct h.2.1.2⟩, h.2.2⟩
    have F := fit_of h.1
    have A := evIn (inferInstance : Ev E w x.1.task.partyList _ _ _) Wire.olds_sub (olds_le F.ok)
    have S {p : Party G → Bool} {c m} (g : Ev E w (x.1.task.partyList.filter p) (many (seatIn x.1.task) 128) c m) :=
      evSeats (g.as (Sub.out _)) F.ok (List.filter_subset_self _)
    unfold takenBy ByteBlame.sortMessages
    apply Ev.le
    · refine evFound (S Ev.want) ((Ev.want (e := x.1.task.partyList.filterMap fun j => ((x.2.1.1 j).bind (complainedOf x.1 j · x.2.1.2)).map fun i => {j, i}) (r := many seatSet 128)).as fun _ u => ⟨u.le (u.1.trans (by decide)), fun e g => ?_⟩) (S Ev.want)
        ((sort_nodup ..).filter _) evNone
      obtain ⟨j, g', e'⟩ := List.mem_filterMap.1 g
      obtain ⟨i, e₁, rfl⟩ := Option.map_eq_some_iff.1 e'
      obtain ⟨d, -, e₂⟩ := Option.bind_eq_some_iff.1 e₁
      have := blamed_spec h.2.1.2.2 e₂
      exact ⟨card_pair this.2.symm, insert_subset (F.ok.1 (mem_olds.1 g')) (singleton_subset_iff.2 (h.2.1.2.1.2 i this.1))⟩
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem crew_olds [Programs.Fair G] (ok : t.Ok) (h : many seat 128 t.partyList w) : crew t t.partyList w :=
  ⟨⟨many_mono (fun _ _ => sized_le (by decide)) h h.1, fun j g => ok.1 (mem_olds.1 g)⟩, sort_nodup ..⟩
end MoulinHelped.Counted.Cheaters.Form
