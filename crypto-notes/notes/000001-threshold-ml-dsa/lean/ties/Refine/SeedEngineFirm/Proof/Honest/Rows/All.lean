import Refine.SeedEngineFirm.Proof.Honest.Rows.Test
/-! # The rows on a check and on a closed attempt -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Rows
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Check (Checks inSlot asRead starRights dotLefts dotRights plain linearIn partsIn smallIn row rowWeight lefts rights keptAt shownAt entry overLanes upto)
open seed_engine.program.firm (Test)
open Slots (Claims order claim first fold next weights before takesAt ringAt smalls wholes starLefts smallAt head blocks lastsIn)
open Account (Each Adds Tri PartsIn linAdds)
open Track (Sited small_facts whole_facts entry_eq ring_small ring_whole lanes_small)
open Slots (TestOk LineOk)
open Refine.SeedEngine.Batch.Check.Proof (dot_getD dot_append error_eq dotPlain)
open Prove (Rows Book)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of IsRing)
variable {aes : Cipher} {k : keys.Keys} {x : Member} {G H : Mem} {vs : Slice (Array U8 64#usize)} {d c i : ℕ} {mg : ℕ → Bytes} {w w' v v' : Making} {s : List Fs}

theorem told_pair (K : Ctx aes k x G H vs d) (Z : IsRing x.plan (c, i)) (le : (tallies x.plan)[c]!.commit.val ≤ d)
    (g : (hold aes k x G vs mg (some c)).Ready) (h : (shade x H vs (some c)).Ready) (P : Pair w.book v.book s) (ow : Owes x c w.ends v.ends)
    (rs : ∀ p ∈ (shade x H vs (some c)).whole, Rest x p (w.rest p) (v.rest p)) {o}
    (eo : o = (tallies x.plan)[c]!.tests.val.flatMap fun t => t.lasts.val.map fun a => shownAt x.plan x.mem a.place.val)
    (e1 : Gets ((hold aes k x G vs mg (some c)).told c o i) w () w') (e2 : Gets ((shade x H vs (some c)).told c o i) v () v') :
    Pair w'.book v'.book s ∧ (w'.rest = w.rest ∧ w'.ends = w.ends) ∧ v'.rest = v.rest ∧ v'.ends = v.ends := by
  have hi : i < (tallies x.plan)[c]!.tests.val.length := by simpa only [ringsOf, List.length_map] using Z.2
  have m : testAt x.plan c i ∈ (tallies x.plan)[c]!.tests.val := bang_mem hi
  have p1 := Sheet.Run.told_cases e1
  have p2 := Sheet.Run.told_cases e2
  dsimp only at p1 p2
  split at p1
  swap
  · cases p1
  rename_i mem
  rw [if_pos (by exact mem)] at p2
  change (testAt x.plan c i).ring ∈ _ at mem
  change ∃ z, Sheet.Run.inBook _ (testAt x.plan c i) _ (List.map _ (wholeIn (testAt x.plan c i)) ++ _)
    (o.drop (((tallies x.plan)[c]!.tests.val.take i).map _).sum) _ = _ ∧ _ at p1 p2
  have r := Track.rules K.L.firm (Z.test K.L.firm)
  have ow := ow i Z.2
  dsimp only at r ow
  have op : ∀ n < (testAt x.plan c i).lasts.val.length, (o.drop (((tallies x.plan)[c]!.tests.val.take i).map (·.lasts.val.length)).sum)[n]! =
      shownAt x.plan x.mem (testAt x.plan c i).lasts.val[n]!.place.val := fun n h => by
    rw [eo]
    conv_lhs => enter [1, 2]; rw [← List.take_append_drop i (tallies x.plan)[c]!.tests.val, List.drop_eq_getElem_cons hi, ← bang hi, List.flatMap_append, List.flatMap_cons]
    rw [List.drop_left' (by simp [List.length_flatMap]), bang h]
    simp only [testAt] at h ⊢
    rw [bang (by simp only [List.length_append, List.length_map]; omega), List.getElem_append_left (by simpa only [List.length_map] using h), List.getElem_map]
  generalize List.drop _ o = o' at op p1 p2
  generalize et : testAt x.plan c i = t at op p1 p2 r ow m mem
  have fin {R T : Type} [CommRing R] {C : Field R T} {pt slot ring} {A : Lane ring R} {mk} (W : Wears x.plan t C A mk) (L : Sited C pt slot x.plan)
      (ht : TestOk C x.plan t) {a b a' b' sp} (good : Good a b sp) := test_good (mg := mg) (a' := a') (b' := b') K Z et W L ht le (g t m) (h t m)
    (ra := (wholeIn t).map w.rest ++ [w.ends[i]!]) (rb := (wholeIn t).map v.rest ++ [v.ends[i]!])
    (fun n hn => by simpa [List.getElem?_append_left, hn] using rs _ (List.mem_flatMap.2 ⟨t, m, List.getElem_mem hn⟩)) (by simpa using ow) (fun n h => bang h ▸ op n h) good
  obtain ⟨⟨_ | _, y⟩, p1, q1⟩ := p1 <;> cases q1
  obtain ⟨⟨_ | _, z⟩, p2, q2⟩ := p2 <;> cases q2
  refine ⟨?_, ⟨rfl, rfl⟩, rfl, rfl⟩
  have V := K.L.firm.terms
  unfold Sheet.Run.inBook at p1 p2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with e | e | e | e <;> simp only [e] at p1 p2 r <;> obtain ⟨⟨_, _⟩, p3, q1⟩ := Option.map_eq_some_iff.1 p1 <;>
    obtain ⟨⟨_, _⟩, p4, q2⟩ := Option.map_eq_some_iff.1 p2 <;> cases q1 <;> cases q2
  · exact ⟨P.short, fin (wearsK e) (Track.sitedK V) r P.k p3 p4, P.f, P.p, P.two, P.b', P.g, P.stars, P.grids⟩
  · exact ⟨P.short, P.k, fin (wearsF e) (Track.sitedF V) r P.f p3 p4, P.p, P.two, P.b', P.g, P.stars, P.grids⟩
  · exact ⟨P.short, P.k, P.f, fin (wearsP e) (Track.sitedP V) r P.p p3 p4, P.two, P.b', P.g, P.stars, P.grids⟩
  · exact ⟨P.short, P.k, P.f, P.p, fin (wearsL K.L.firm.toFramed.degree e) (Track.sitedL V (by omega)) r.2.2 P.two p3 p4, P.b', P.g, P.stars, P.grids⟩
theorem all_pair (K : Ctx aes k x G H vs d) {lines last y} {check : Option ℕ} (hl : last ≤ d ∧ last ≤ rounds x.plan)
    (hc : ∀ c ∈ check, c < (tallies x.plan).length ∧ (tallies x.plan)[c]!.commit.val ≤ last)
    (tg : ∀ u ∈ (shade x H vs check).wanted lines last, (G.points u).There) (g : (hold aes k x G vs mg check).Ready) (h : (shade x H vs check).Ready)
    (e : logAt x.plan x.views x.mem.publics d = some y) (I : Inv x w v s) (e1 : Gets ((hold aes k x G vs mg check).all lines last y) w () w')
    (e2 : Gets ((shade x H vs check).all lines last y) v () v') : ∃ s, Pair w'.book v'.book s := by
  obtain ⟨_, w1, p1, p2⟩ := gets_bind e1
  obtain ⟨_, v1, q1, q2⟩ := gets_bind e2
  obtain ⟨⟨s, P, -⟩, R⟩ := rounds_pair K hl hc tg I p1 q1
  cases check with
  | none =>
    obtain ⟨-, rfl⟩ := gets_pure p2
    obtain ⟨-, rfl⟩ := gets_pure q2
    exact ⟨s, P⟩
  | some c =>
    obtain ⟨_, w2, p3, p4⟩ := gets_bind p2
    obtain ⟨_, v2, q3, q4⟩ := gets_bind q2
    obtain ⟨-, rfl⟩ := gets_pure p4
    obtain ⟨-, rfl⟩ := gets_pure q4
    obtain ⟨o, w3, p5, p6⟩ := gets_bind p3
    obtain ⟨o', v3, q5, q6⟩ := gets_bind q3
    obtain ⟨p7, rfl⟩ := gets_except p5
    obtain ⟨q7, rfl⟩ := gets_except q5
    obtain rfl := Option.some.inj (p7.symm.trans q7)
    obtain ⟨lt, le⟩ := hc c rfl
    obtain ⟨ow, rs⟩ := R c rfl
    have eo := opened_eq K lt (le.trans hl.1) e p7
    exact ⟨s, (pair_loop (ι := Unit) (I := fun w v => Pair w.book v.book s ∧ Owes x c w.ends v.ends ∧ ∀ p ∈ (shade x H vs (some c)).whole, Rest x p (w.rest p) (v.rest p))
      (Q := fun _ _ _ => True) (T := fun _ _ => True) _ (fun i hi w v w' v' ⟨P, ow, rs⟩ e1 e2 => by
        obtain ⟨a, ⟨b1, b2⟩, b3, b4⟩ := told_pair K ⟨lt, by rw [ringsOf, List.length_map]; exact List.mem_range.1 hi⟩ (le.trans hl.1) g h P ow rs eo e1 e2
        exact ⟨by rw [b1, b2, b3, b4]; exact ⟨a, ow, rs⟩, fun _ _ => trivial⟩) ⟨P, ow, rs⟩ p6 q6).1.1⟩
theorem wanted_lt (L : Live k x) {lines last check} (hl : last ≤ rounds x.plan) (h1 : ∀ i ∈ lines, i < x.plan.lines.val.length)
    (hc : ∀ c ∈ check, c < (tallies x.plan).length) : ∀ u ∈ (shade x H vs check).wanted lines last, u < x.plan.nodes.val.length := fun u hu => by
  rcases List.mem_append.1 hu with hu | hu
  · rcases List.mem_append.1 hu with hu | hu
    · obtain ⟨i, hi, hu⟩ := List.mem_flatMap.1 hu
      obtain ⟨a, b, -⟩ := line_wires L.firm L.run (h1 i hi)
      refine b u ?_
      simp only [readBy, rowWires, reads, formWires, shade, a, nats, List.flatMap_nil, List.nil_append, List.map_append, List.mem_append] at hu ⊢
      tauto
    · cases check with
      | none => cases hu
      | some c =>
        have := (Safe.tally_ok L.firm (hc c rfl)).ranges.2.2.1
        have := List.mem_range'_1.1 hu
        dsimp only [shade] at *; omega
  · simp only [List.mem_flatMap] at hu
    obtain ⟨r, hr, i, hi, a, ha, hu⟩ := hu
    have hr := List.mem_range'_1.1 hr
    exact wires_lt L.firm.toFramed (load_places L.firm L.run hr.1 (by omega) (bang_mem (List.mem_range.1 (List.mem_of_mem_filter hi))) ha).2.1 hu
theorem wanted_same {lines last check} (G : Mem) : (shade x H vs check).wanted lines last = (shade x G vs check).wanted lines last := rfl
theorem rows_zero : RowsZero := fun W aes k x d u s p o p' o' lines check g h K R O ro ⟨_, uk, sk, S, un, sn, sr, lg, sm⟩ pj oj hl e1 e2 r1 r2 C => by
  have L := ran_live R
  obtain ⟨_, ⟨_, _, gm⟩, _, _, uc, um⟩ := u
  obtain ⟨_, ⟨_, _, hm⟩, _, rc, sc, sm'⟩ := s
  obtain ⟨rfl, rfl, rfl, rfl⟩ := S.plans
  dsimp only at uk sk un sn sr lg sm
  subst uk sk un sn sr
  have dv : (logIn rc).views = rc.views.deref.val.map (bytes ·.val) := by rw [deref_val]; rfl
  have vw : rc.views.deref.val.map (bytes ·.val) = x.views.take (d + 1) ∧ d < x.views.length := by
    unfold logAt at lg
    dsimp only at lg
    split at lg
    exacts [⟨dv.symm.trans (congrArg (·.views) (Option.some.inj lg)).symm, ‹_ ∧ _›.1⟩, nomatch lg]
  have dn : (logIn rc).done = d := by
    rw [Log.done, dv, vw.1, List.length_take]; omega
  have ms : (sm' · x.me) = (x.sent.getD · []) := funext sm
  simp only [Reading.rows, Reading.scene, Reading.last, Glass.bent, pj, oj, dn, ms, roundLabel, dv, commit_bent, all_bent, asks_bent, Option.map_some, Option.map_none,
    fun b m a w => wanted_bent (P := x.plan) (b := b) (x := m) (j := x.me) (views := rc.views.deref) (msg := a) (word := w) (check := check) hm (x.sent.getD · []) none] at e1 e2
  have hc (c) (m : c ∈ check) : c < (tallies x.plan).length := by
    rcases hl with ⟨_, a, -, rfl⟩ | ⟨_, -, _, -, rfl⟩
    exacts [Option.mem_unique m rfl ▸ a, nomatch m]
  have lt := wanted_lt (H := hm) (vs := rc.views.deref) (lines := lines) L (min_le_right d _) (fun i hi => by
    rcases hl with ⟨c, a, rfl, -⟩ | ⟨_, -, _, rfl, -⟩
    · obtain ⟨t, ht, hi⟩ := List.mem_flatMap.1 hi
      exact (Safe.test_facts ((Safe.tally_ok L.firm a).tests t ht)).1 i hi
    · exact List.mem_range.1 (List.mem_of_mem_filter hi)) hc
  split at e1
  swap
  · cases e1
  rename_i c1
  split at e2
  swap
  · cases e2
  split at e1
  · cases e1
  rename_i o1
  split at e2
  · cases e2
  rename_i o2
  split at e1
  swap
  · cases e1
  rename_i g1
  split at e2
  swap
  · cases e2
  rename_i g2
  obtain ⟨⟨_, w⟩, e3, q1⟩ := Option.map_eq_some_iff.1 e1
  obtain ⟨⟨_, v⟩, e4, q2⟩ := Option.map_eq_some_iff.1 e2
  clear e1 e2
  cases q1
  cases q2
  obtain ⟨S', tg⟩ := split_form W K R O S lt (not_not.1 o1) (not_not.1 o2)
  refine ⟨?_, S'⟩
  clear o1 o2
  simp only [shade] at S' tg
  generalize Glass.form aes _ (some k) _ _ = y at S' tg g1 e3
  generalize Glass.form aes _ none _ _ = z at S' g2 e4
  obtain ⟨_, ⟨_, _, G⟩⟩ := y
  obtain ⟨_, ⟨_, _, H⟩⟩ := z
  obtain ⟨rfl, rfl, rfl, rfl⟩ := S'.plans
  obtain ⟨s, P⟩ := pair_of C
  have one := single_of L.firm O
  have K' : Ctx aes k x G H rc.views.deref d := ⟨W, L, ran_past R one, ran_func R one, O, ro, ran_stands W K R, S', vw⟩
  replace e3 : Gets ((hold aes k x G rc.views.deref (um · x.me) check).all lines (min d (rounds x.plan)) (logIn rc)) ⟨p.book, noVecs, [], []⟩ () w := e3
  replace e4 : Gets ((shade x H rc.views.deref check).all lines (min d (rounds x.plan)) (logIn rc)) ⟨o.book, noVecs, [], []⟩ () v := e4
  have le (c) (m : c ∈ check) : (tallies x.plan)[c]!.commit.val ≤ min d (rounds x.plan) := by
    obtain rfl : check = some c := m
    simpa only [Scene.commit, Option.elim_some, dn] using c1.2.2.2.2
  obtain ⟨s', P'⟩ := all_pair K' ⟨min_le_left .., min_le_right ..⟩ (fun c m => ⟨hc c m, le c m⟩) (by rw [wanted_same hm]; exact tg) (ready_bent g1) (ready_bent g2) lg
    (s := s) (v := ⟨o.book, noVecs, [], []⟩) ⟨P, Eq.refl [], fun _ m => absurd m List.not_mem_nil⟩ e3 e4
  exact P'.clear (by have := r1.2.1; rw [cap_eq]; dsimp only at this; omega) (by have := r2.2.1; rw [cap_eq]; dsimp only at this; omega)

end Refine.SeedEngineFirm.Honest.Rows
