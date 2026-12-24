import SpongeKem.ReadsNamesA
import SpongeKem.ReadsNamesB
/-! The store with names goes together with its copy. -/
namespace E2E.AO
open MM Fields Classical Skel E2E E2E.RO E2E.AK
variable {K : Kem1} (Z : Alt K) (cd : Codec)

abbrev Tw (r : BAA K × NSt K) (r' : BAA Z.kem × NSt Z.kem) : Prop := r' = (fAA Z r.1, tNS Z r.2)
theorem giveN_sim (s : NSt K) (n) : SimN Z (Tw Z) (s.give n) ((tNS Z s).give (tN Z n)) := .ret (by rw [Tw, lenN_t, pushN_t]; rfl)
theorem newN_sim (s : NSt K) (n) : SimN Z (Tw Z) (if n ∈ s.names then s.give n else born s n fun s => s.give n)
    (if tN Z n ∈ (tNS Z s).names then (tNS Z s).give (tN Z n) else born (tNS Z s) (tN Z n) fun s => s.give (tN Z n)) :=
  .ite (names_t Z s n) (fun _ => giveN_sim Z s n) fun _ => born_sim _ _ (giveN_sim Z s n)
theorem againN_sim (s : NSt K) (c n) : SimN Z (Tw Z) (.ret (.a (.ct c s.names.length), s.push n))
    (.ret (.a (.ct c (tNS Z s).names.length), (tNS Z s).push (tN Z n))) := .ret (by rw [Tw, lenN_t, pushN_t]; rfl)
theorem opened_t (made : List (Party × K.CT × Nat)) (l : List (Made Z.kem)) :
    (made.filterMap fun x => (l.find? (·.ct = x.2.1)).map (x.2.2, ·)) =
      tT id (fM Z) (made.filterMap fun x => ((l.map (bM Z)).find? (·.ct = x.2.1)).map (x.2.2, ·)) := by
  rw [tT, List.map_filterMap]
  refine congrArg (List.filterMap · made) (funext fun x => ?_)
  rw [find_t (bM Z) l (p := (·.ct = x.2.1)) fun _ => Iff.rfl, Option.map_map, Option.map_map]
  rfl
theorem corruption_sim (s : NSt K) (p) : SimN Z (Tw Z) (boxN cd s (.corruption p)) (boxN cd (tNS Z s) (.corruption p)) := by
  have e : ((tNS Z s).encs.filterMap fun e => if Under p e.1.1.1 then some e.2.1 else none) =
      s.encs.filterMap fun e => if Under p e.1.1.1 then some e.2.1 else none := by
    simp only [tNS, tT, List.filterMap_map, Function.comp_def, under_t]
  simp only [boxN]
  rw [e]
  refine kask_sim (.corruption p _) fun a => ?_
  cases a with
  | opened e d l =>
    refine sask_sim trivial fun _ => born_sim _ _ ?_
    rw [show (tNS Z s).made = s.made from rfl, opened_t, show (tNS Z s).opn = tT id (fM Z) s.opn from rfl, tT, tT, ← List.map_append]
    refine label_sim (fun t => ?_) (.hedge p :: s.names) { s with corrupted := p :: s.corrupted, opn := _ }
    exact .ret (by rw [Tw, ← lab_t Z t]; rfl)
  | _ => exact .fail
theorem pairN_sim (s : NSt K) (a b i j cx lo hi) :
    SimN Z (Tw Z) (boxN cd s (.q (.pair a b i j cx lo hi))) (boxN cd (tNS Z s) (.q (.pair a b i j cx lo hi))) := by
  have o : SimN Z (Tw Z) (.ret (.halt, s)) (.ret (.halt, tNS Z s)) := .ret rfl
  simp only [boxN, nameN_t]
  generalize s.name a = u, s.name b = v
  rw [show (if i < j then KN.pair (tN Z u) (tN Z v) i j cx lo hi else .pair (tN Z v) (tN Z u) j i cx lo hi) =
    tN Z (if i < j then .pair u v i j cx lo hi else .pair v u j i cx lo hi) by split <;> rfl, memo_t]
  generalize (if i < j then KN.pair u v i j cx lo hi else .pair v u j i cx lo hi) = n
  have fin := fun (t : NSt K) m => giveN_sim Z { t with memo := (n, m) :: t.memo } m
  cases look s.memo n with
  | some m => exact giveN_sim Z s m
  | none =>
    refine halfN_sim o u (.pair i j cx lo hi) fun t x => halfN_sim o v (.pair j i cx lo hi) fun t y => .ite (or_congr (shut_t ..) (shut_t ..))
      (fun _ => sask_sim trivial fun _ => sask_sim trivial fun _ => sask_sim trivial fun _ => born_sim _ _ (fin t n)) fun _ => ?_
    rw [findLab_t]
    cases t.lab.find? _ with
    | some e => exact fin t e.1
    | none => exact mark_sim _ _ fun t => fin t (.val _)
theorem encsN_t (s : NSt K) (x : (KN K × Tk) × E2E.Id × E2E.Id) :
    look (tNS Z s).encs ((tN Z x.1.1, x.1.2), x.2) = (look s.encs x).map fun y => (y.1, tN Z y.2) :=
  look_tT (c := fun x : (KN K × Tk) × E2E.Id × E2E.Id => ((tN Z x.1.1, x.1.2), x.2)) (inj_E Z) (fun y : K.CT × KN K => (y.1, tN Z y.2)) s.encs x
theorem encN_sim (s : NSt K) (sv tk i j p) :
    SimN Z (Tw Z) (boxN cd s (.q (.enc sv tk i j p))) (boxN cd (tNS Z s) (.q (.enc sv tk i j p))) := by
  have o : SimN Z (Tw Z) (.ret (.halt, s)) (.ret (.halt, tNS Z s)) := .ret rfl
  simp only [boxN, nameN_t]
  rw [encsN_t Z s ((s.name sv, tk), i, j)]
  cases look s.encs ((s.name sv, tk), i, j) with
  | some c => exact againN_sim Z s c.1 c.2
  | none =>
    refine kask_sim (.enc p) fun a => ?_
    cases a with
    | ct e ct x =>
      refine .ite Iff.rfl (fun _ => o) fun _ => sask_sim trivial fun _ => sask_sim trivial fun _ => .ret ?_
      rw [Tw, lenN_t, ← pushN_t]
      cases x <;> rfl
    | _ => exact o
theorem boxN_sim (s : NSt K) (q : BQA K) :
    SimN Z (fun r r' => r' = (fAA Z r.1, tNS Z r.2)) (boxNE Z.enc cd s q) (boxN cd (tNS Z s) (tQA Z q)) := by
  have o : SimN Z (Tw Z) (.ret (.halt, s)) (.ret (.halt, tNS Z s)) := .ret rfl
  rcases q with q | c | p
  · cases q with
    | hash x => exact .same fun _ => .ret rfl
    | ro c => exact callN_sim (fun _ _ => by exact .ret rfl) o c
    | ek p => exact kask_sim (.ek p) fun a => by cases a <;> first | exact .fail | exact .ret rfl
    | mention y => exact .ret rfl
    | tell h =>
      refine .ret (Prod.ext (congrArg BAA.a ?_) rfl)
      have e := lab_t Z s (s.name h)
      rw [nameN_t]
      generalize s.name h = n at e
      cases n <;> first | rfl | (simp only [tN] at e ⊢; rw [e]; split <;> rfl)
    | hedge p => exact sask_sim trivial fun _ => newN_sim Z s (.hedge p)
    | derive h c =>
      simp only [boxNE, boxN, tQA, tQ, nameN_t, len_tK]
      exact .ite (tree_t Z c) (fun _ => sask_sim trivial fun _ => newN_sim Z s (.der (s.name h) c)) fun _ =>
        .ite (by rw [ncls_t, head_t]) (fun _ => head_sim _ c fun v => giveN_sim Z s (.val v)) fun _ => at_sim (fun t _ => giveN_sim Z t (.val _)) o h c
    | enc sv tk i j p => exact encN_sim Z cd s sv tk i j p
    | encTo sv tk i j e =>
      simp only [boxNE, boxN, tQA, tQ, nameN_t]
      exact show_sim (.row (s.name sv) (.coins tk i j e)) fun z => againN_sim Z { s with decd := _ :: s.decd } _ (.val _)
    | dec p ct =>
      refine kask_sim (.dec p ct) fun a => ?_
      rw [show (tNS Z s).made = s.made from rfl]
      cases s.made.find? _ with
      | some e => exact giveN_sim Z { s with decd := ct :: s.decd } (.base e.2.2)
      | none => cases a <;> first | exact .fail | exact giveN_sim Z { s with decd := ct :: s.decd } (.val _)
    | pair a b i j cx lo hi => exact pairN_sim Z cd s a b i j cx lo hi
    | eval h c => exact at_sim (fun _ _ => by exact .ret rfl) o h c
    | check h c n tag => exact at_sim (fun _ _ => by exact .ret rfl) o h c
    | vkey th i w l => exact tags_sim o th i w l s fun t _ => giveN_sim Z t (.val _)
    | «seal» sk th i w m hs => exact at_sim (fun t _ => .ret (by simp only [nameN_t, jv_t]; rfl)) o sk (.stream th i w)
    | sum sk b => exact .ret (by simp only [nameN_t, jv_t]; rfl)
  · exact callN_sim (fun t _ => .ret (by rw [lenN_t]; exact congrArg _ (pushN_t Z t (.val [])))) o c
  · exact corruption_sim Z cd s p
theorem names_sim (T : AP K Bool) : Sim (fun q q' => q' = tOQ Z q) (bOA Z) Eq (((runE Z.enc cd true T {}).via slotsBy []).map fun _ => ())
    (kemProgA cd (tA Z T)) := names_of Z cd (boxN_sim Z cd) T
end E2E.AO
