import Graupel.Keygen.Joins.Proof.Own.Alike
/-! # A pass keeps the relation -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links.Joins.Own
open Classical Finset Function Common Whole _root_.Graupel.Keygen.Joins
open Moulin.Engine (Crs scene)
open MoulinUnaided MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Probed
open MoulinUnaided.EngineWire.Apart (leaves_map leaves_mono leaves_bind leaves_all leaves_state link_same)
open Program (rest rules Sized)
open Effects (sight)
open Links.Own (Notes rows Cuts Full owed entry_rows fits_of_full tag_iff full_of_tags)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {α : Type} {F : After J.late.Hist α}
  {Q : ℕ} {L : Limits} {n : ℕ} {X υ : Type} {RX : X → Type} {H : Cuts J RX υ} {s : Crs (Program.setup T N C R)}
  {S : Moulin.Engine.Run (Program.setup T N C R) → Prop} {w : EngineWire.Whole J.engine} {k k' : (Later J loads F Q).σ}
  {p : J.late.Name × Party → Option (List J.late.Past)} {v v' : Store J} {ν : Notes J} {gone : J.late.Name → Option (List J.late.Past)}
  {leads : List ℕ} {U : υ}

theorem tests_low (y : Named J.engine) (i d tags l) (v : Store J) : ∃ M, ((lastTests y i d tags l).via fun y => .ask (.inr (.inr y)) .ret).serve
    (low loads F Q H) (U, v) = pure (l.map (Finds y v i d tags), U, M, v.2) ∧ Grow v (M, v.2) ∧
      ∀ t, M.read t → v.1.read t ∨ ∃ j ∈ l, j ∉ (Program.setup T N C R).C ∧ t = sideOf i (lastIn j i d) := by
  obtain ⟨M, e, q⟩ := tests_probe (Z := Outer J) (V := Outer.Ans) y i d tags l v
  refine ⟨M, ?_, q⟩
  rw [serve_via, ← serve_abs (h := probe) (U, ·) fun y u => by exact (serve_call (low loads F Q H) (.inr (.inr y)) (U, u)).symm, e]; rfl
theorem under_name (t) (u : υ × Store J) : under L n H s (.inl (.inl (.base (.inl (.name t))))) ((w, k), u) =
    pure (some (), (w, ((t, k.1.1.2), k.1.2), k.2), u) := by rw [under_base]; rfl
theorem under_pass {c : ℕ} {a} (e : w.2.2.1.runs[c]? = some a) (hN : N ≤ 128) (b : Bare a.dg.1) (h : a.Leads ∧ a.kept.isSome ∧ c ∉ w.2.2.1.passed)
    {o} (ho : Moulin.Engine.World.entry (rules T N C R n) s ⟨w.2.2.1.runs, [], [], []⟩ a = some o) (ht : o.t = a.dg.1) {tags}
    (f : ∀ j ≠ a.party, Finds w.2.2.2.1.1 v a.party a.dg tags j) {k₁} (hk : (many J.late T N C loads F Q).enter
      (fun j => Moulin.Engine.nth (fun i => Program.held (Program.unlisted ((Engine.honestPart o).shares i))) j) k.1 = pure k₁) (x) :
    ∃ M, under L n H s (.inl (.inl (.pass c x tags))) ((w, k), U, v) = pure (some (), (repass (c :: w.2.2.1.passed) w, k₁, k.2), U, M, v.2) ∧
      Grow v (M, v.2) ∧ ∀ t, M.read t → v.1.read t ∨ ∃ j ≠ a.party, j ∉ (Program.setup T N C R).C ∧ t = sideOf a.party (lastIn j a.party a.dg) := by
  obtain ⟨M, e', q, r⟩ := tests_low (loads := loads) (F := F) (Q := Q) (H := H) (U := U) w.2.2.2.1.1 a.party a.dg tags
    (((a.dg.1.old ∪ a.dg.1.new).erase a.party).sort (· ≤ ·)) v
  refine ⟨M, ?_, q, fun t m => (r t m).imp_right fun ⟨j, x, y⟩ => ⟨j, ne_of_mem_erase ((mem_sort _).1 x), y⟩⟩
  have hand : (Later J loads F Q).enter x o k = pure (some (), k₁, k.2) := by
    refine (if_pos (show o.t.old = univ from ht ▸ b.2)).trans ?_
    show _ <$> (_ <$> (many J.late T N C loads F Q).enter _ k.1) = _
    erw [hk]; rfl
  have up {β : Type} (y : Probes J.engine β) : (y.via fun y => (.ask (.inr y) .ret : LinesP (face J loads F Q) J.engine _)).serve
      (atopP (RX := RX) (Later J loads F Q)) k = (·, k) <$> y.via fun y => .ask (.inr (.inr y)) .ret := Apart.left_serve (fun _ _ => rfl) y k
  rw [under, netP, hostP, lines_pass _ _ _ _ e ((card_le_univ _).trans (by simp; omega)) h ho, serve_seq, up,
    bind_map_left, serve_map, serve_seq, e', pure_bind]
  dsimp only
  rw [if_pos (by exact List.forall_mem_map.2 fun j m => f j (ne_of_mem_erase ((mem_sort _).1 m))), Apart.ask_serve, atopP, Moulin.Engine.After.around, hand]
  rfl
variable (hL : Laters) (hS : Sounds (rules T N C R n) S) (I : Alike n s S w k k' p v v' ν gone leads) {c : ℕ}
  {a : Moulin.Engine.Run (Program.setup T N C R)} (e : a ∈ w.2.2.1.runs[c]?) (b : Bare a.dg.1) (q : a.kept.isSome)
include I in
theorem Alike.passes {gone' leads' M M'} {k₂ k₂' : (Later J loads F Q).σ} (g : Grow v (M, v.2)) (f : Fewer (M, v.2) (M', v'.2))
    (h₁ : ∀ y ≠ nameOf a.dg, gone' y = gone y) (h₂ : gone' (nameOf a.dg) = some a.dg.2) (h₃ : Full w.2.2.1.runs (nameOf a.dg) a.dg.2)
    (h₄ : ∀ c ∈ leads', c ∈ leads ∨ ∃ x ∈ w.2.2.1.runs[c]?, x.kept.isSome ∧ x.dg = a.dg) (h₅ : ∀ l ∈ gone (nameOf a.dg), l = a.dg.2)
    (h : Sessions Q (fun y => ν.went y ∨ y = nameOf a.dg) (fun y => ν.done y ∨ y = (nameOf a.dg, .ofNat 128 a.party))
      (owed n s w.2.2.1.runs) k₂.1.2 k₂'.1.2) (z : k₂'.1.1.2 = k₂.1.1.2) :
    Alike n s S w k₂ k₂' (update p (nameOf a.dg, .ofNat 128 a.party) a.dg.2) (M, v.2) (M', v'.2)
      { ν with done := fun y => ν.done y ∨ y = (nameOf a.dg, .ofNat 128 a.party), went := fun y => ν.went y ∨ y = nameOf a.dg } gone' leads' := by
  refine ⟨f, mt g.late.1 I.early, I.agrees, I.known.grow (.of g rfl), fun y => ?_, fun y => ?_, fun y l m => ?_, fun y l m => ?_, fun c m => ?_, h, z⟩
  · by_cases x : y = (nameOf a.dg, .ofNat 128 a.party)
    exacts [by simp [x], by rw [update_of_ne x]; exact (or_iff_left x).trans (I.done y)]
  · by_cases x : y = nameOf a.dg <;> simp [x, I.went, h₁, h₂]
  · by_cases x : y = (nameOf a.dg, .ofNat 128 a.party)
    · subst x; rw [update_self] at m; cases m; exact h₂
    have := I.same y l ((update_of_ne x ..).symm.trans m)
    by_cases z : y.1 = nameOf a.dg
    · rw [z, h₂, h₅ l (z ▸ this)]
    · exact (h₁ _ z).trans this
  · by_cases z : y = nameOf a.dg
    · subst z; cases Option.mem_unique m h₂; exact h₃
    · exact I.full y l ((h₁ y z).symm.trans m)
  · rcases h₄ c m with m | ⟨x, m, y, z⟩
    exacts [(I.leads c m).imp fun _ y => ⟨y.1, y.2.1, .inl y.2.2⟩, ⟨x, m, y, .inr (by rw [z])⟩]
include hS I e b q
theorem Alike.replies {l} (m : l ∈ gone (nameOf a.dg)) : l = a.dg.2 := by
  obtain ⟨_, x, _, y, -, z, -⟩ := I.full _ l m a.party (hS.honest (I.known.sound c a e))
  cases x.symm.trans (I.known.place e (I.known.long hS e b q)).2.2
  cases Option.mem_unique e y
  exact (congrArg Prod.snd z).symm
theorem Alike.owes {x} (h : owed n s w.2.2.1.runs (nameOf a.dg) (.ofNat 128 a.party) x) : x = rows n s a :=
  h a.party (hS.honest (I.known.sound c a e)) rfl c (I.known.place e (I.known.long hS e b q)).2.2 a e
include hL in
/-- The first pass in a session makes the least honest party pass. -/
theorem first_pass (hN : N ≤ 128) (x) {M} (g : Grow v (M, v.2)) (no : ¬ ν.went (nameOf a.dg)) (full : Full w.2.2.1.runs (nameOf a.dg) a.dg.2) :
    ∃ z, ((((Moulin.Engine.honest a.dg.1.old).head?.bind fun h => ((nameOf a.dg).2 h).getLeft?.map (h, ·)).elim (pure none) fun h =>
        (.ask (.inl (.inl (.pass h.2 x fun j => (ν.tag (nameOf a.dg) a.dg.2 h.1 j).getD 0))) .ret :
          Prog (Ask J loads F Q X) (Ask.Ans RX) (Option Unit))).serve noting { ν.b with passed := gone }).serve (under L n H s)
        ((repass leads w, k'), U, v') = pure ((some (), z.1), z.2) ∧
      Follow n s S (((w, (k.1.1, seat J Q (nameOf a.dg) (.ofNat 128 a.party) (rows n s a) k.1.2), k.2),
        update p (nameOf a.dg, .ofNat 128 a.party) a.dg.2), U, M, v.2)
        ({ ν with done := fun y => ν.done y ∨ y = (nameOf a.dg, .ofNat 128 a.party), went := fun y => ν.went y ∨ y = nameOf a.dg }, z) := by
  have ha := hS.honest (I.known.sound c a e)
  have p₁ := (I.known.place e (I.known.long hS e b q)).1
  obtain ⟨h, hh⟩ : ∃ h, (Moulin.Engine.honest a.dg.1.old).head? = some h := Option.isSome_iff_exists.1 (List.isSome_head?.2
    (List.ne_nil_of_mem (a := a.party) ((mem_sort _).2 (mem_sdiff.2 ⟨b.2 ▸ mem_univ _, ha⟩))))
  obtain ⟨c', m, a', e', rfl, d, q'⟩ := full h (mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_head? hh))).2
  replace d : a'.dg = a.dg := by rw [d, p₁]
  have b' : Bare a'.dg.1 := d ▸ b
  have new : gone (nameOf a.dg) = none := by simpa [I.went] using no
  obtain ⟨o, ho, ht, hr⟩ := entry_rows hS I.known s e' b' q'
  let give : Party → Held := fun j => Moulin.Engine.nth (fun i => Program.held (Program.unlisted ((Engine.honestPart o).shares i))) j
  have owe (j) : owed n s w.2.2.1.runs (nameOf a.dg) j (give j) := by
    rintro i hi rfl c m u r
    obtain ⟨_, m', _, r', rfl, y, z⟩ := full i hi
    cases m.symm.trans m'; cases Option.mem_unique r r'
    have : (Fin.ofNat 128 u.party.val).val = u.party.val := Nat.mod_eq_of_lt (u.party.2.trans_le hN)
    rw [← hr c u r (by rw [y, p₁, d]) z]
    simp only [give, Moulin.Engine.nth, this, u.party.2, dif_pos]
  obtain ⟨l, en, ss⟩ := (hL _ _ _ _ J loads _ F _ _ _ _ _ _ I.sessions).2.2.1 (nameOf a.dg) (.ofNat 128 a.party) give k'.1.1.2 no
    (fun j z => by obtain ⟨l, z⟩ := Option.isSome_iff_exists.1 ((I.done _).1 z); cases new.symm.trans (I.same _ l z)) owe
  rw [I.owes hS e b q (owe _)] at ss
  obtain ⟨M', up, g', rd⟩ := under_pass (L := L) (H := H) (w := repass leads w) (k := (((nameOf a.dg, k'.1.1.2), k'.1.2), k'.2)) (U := U) (v := v') e' hN b'
    ⟨by rw [Moulin.Engine.Run.Leads, d]; exact hh, q', fun z => by
      obtain ⟨_, r, -, z⟩ := I.leads c' z
      cases Option.mem_unique r e'; exact no (d ▸ z)⟩ ho ht (tags := fun j => (ν.tag (nameOf a.dg) a.dg.2 a'.party j).getD 0)
    (fun j z => by
      have := fits_of_full hS I.known I.agrees e' b' q' (d ▸ full) z
      rw [d] at this ⊢
      rw [Finds, I.fewer.tagAt]; exact this) en x
  refine ⟨({ ν.b with passed := update gone (nameOf a.dg) a.dg.2 }, (repass (c' :: leads) w, ((nameOf a.dg, k'.1.1.2), l), k'.2), U, M', v'.2), ?_,
    _, _, _, _, rfl, I.passes g ⟨I.fewer.1, g'.cut.trans (I.fewer.2.1.trans g.cut.symm), fun t z => ?_,
      fun z => g.late.2 (I.fewer.2.2.2 (g'.late.1 z))⟩ (fun y z => update_of_ne z ..) (update_self ..) full (fun c z => ?_)
      (fun _ z => by cases new.symm.trans z) ss I.shared⟩
  · have n' : ν.b.nonces c' = some (nameOf a.dg).2 := I.agrees.2.1 ▸ d ▸ (I.known.place e' (I.known.long hS e' b' q')).2.1
    have seen : ν.b.seen c' = a.dg.2 := d ▸ ((I.agrees.2.2.2.2 c' a' e').2 (.inr q')).1.symm
    have nm : (a'.dg.1, (nameOf a.dg).2) = nameOf a.dg := by rw [d, ← p₁]
    simp only [hh, Option.bind_some, m, Sum.getLeft?_inl, Option.map_some, Option.elim_some]
    rw [← call, serve_call, noting]
    simp only [keeping, I.agrees.found e', n']
    rw [nm, new, seen]
    simp only [Apart.pass, Prog.via, Prog.bind_eq, Prog.map_eq, Prog.bind, Prog.serve]
    erw [under_name, Prog.bind_ret_left, up]; rfl
  · rcases rd t z with z | ⟨j, x, y, rfl⟩
    · exact g.read _ (I.fewer.2.2.1 t z)
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 q'
    have := (I.known.clear c' a' e' (hS.kept (I.known.sound c' a' e') b' u hu).1 j (by simp [b'.2, x]) y).symm
      (sideOf (J := J) a'.party (lastIn j a'.party a'.dg)).2
    rw [← side_fst a'.party j a'.party .final a'.dg []] at this
    exact g.read _ this.1
  · rcases List.mem_cons.1 z with rfl | z
    exacts [.inr ⟨a', e', q', d⟩, .inl z]
omit e b q in
include hL in
theorem step_pass (hN : N ≤ 128) (c x tags) : Link (Post n s S) (left L n H s (.inl (.inl (.pass c x tags))) (((w, k), p), U, v))
    (right L n H s (.inl (.inl (.pass c x tags))) (ν, { ν.b with passed := gone }, (repass leads w, k'), U, v')) := by
  have shut {M} (g : Grow v (M, v.2)) (h : passing (RX := RX) (.inl (.inl (.pass c x tags))) ν = pure (none, ν)) :
      Link (Post n s S) (pure (none, ((w, k), p), U, M, v.2)) (right L n H s (.inl (.inl (.pass c x tags)))
        (ν, { ν.b with passed := gone }, (repass leads w, k'), U, v')) := by
    rw [right, h]
    exact .pure (.inr ⟨rfl, gone, leads, k', v', rfl, I.later ⟨I.fewer.1, I.fewer.2.1.trans g.cut.symm,
      fun t z => g.read _ (I.fewer.2.2.1 t z), fun z => g.late.2 (I.fewer.2.2.2 z)⟩ (.of g rfl) I.sessions I.shared⟩)
  rw [left, ownP]
  rcases e : w.2.2.1.runs[c]? with _ | a
  · exact shut (.refl v) (by simp only [passing, I.agrees.2.2.1, List.getElem?_map, e, Option.map_none])
  have told (b : Bare a.dg.1) (q : a.kept.isSome) : passing (RX := RX) (.inl (.inl (.pass c x tags))) ν =
      if ¬ ν.done (nameOf a.dg, .ofNat 128 a.party) ∧ ∀ j ∈ univ.erase a.party, ν.tag (nameOf a.dg) a.dg.2 a.party j = some (tags j) then
        (fun _ => (some (), { ν with done := fun y => ν.done y ∨ y = (nameOf a.dg, .ofNat 128 a.party)
                                     went := fun y => ν.went y ∨ y = nameOf a.dg })) <$> if ν.went (nameOf a.dg) then pure none else
          ((Moulin.Engine.honest a.dg.1.old).head?.bind fun h => ((nameOf a.dg).2 h).getLeft?.map (h, ·)).elim (pure none) fun h =>
            .ask (.inl (.inl (.pass h.2 x fun j => (ν.tag (nameOf a.dg) a.dg.2 h.1 j).getD 0))) .ret
      else pure (none, ν) := by
    obtain ⟨p₁, p₂, -⟩ := I.known.place e (I.known.long hS e b q)
    obtain ⟨ts, m⟩ := Option.isSome_iff_exists.1 ((I.known.final c a e b).1.2 q)
    have nm : (a.dg.1, (nameOf a.dg).2) = nameOf a.dg := by rw [← p₁]
    simp only [passing, I.agrees.found e, show ν.b.nonces c = _ from I.agrees.2.1 ▸ p₂, m]
    rw [nm, ← ((I.agrees.2.2.2.2 c a e).2 (.inr q)).1]
    exact if_congr (by simp only [b.1, b.2, true_and]) rfl rfl
  dsimp only [Option.elim_some]
  split_ifs with h
  swap
  · refine shut (.refl v) ?_
    by_cases b : Bare a.dg.1 ∧ a.kept.isSome
    · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 b.2
      rw [told b.1 b.2, if_neg fun z => h ⟨by simpa [hu] using (hS.kept (I.known.sound c a e) b.1 u hu).2.1, b.1, by simpa [I.done] using z.1⟩]
    simp only [passing, I.agrees.found e]
    split
    swap; · rfl
    rename_i ts y _ m; cases y
    exact if_neg fun z => b ⟨⟨z.1, z.2.1⟩, (I.known.final c a e ⟨z.1, z.2.1⟩).1.1 (by simp [m])⟩
  obtain ⟨q, b, new⟩ := h
  replace q : a.kept.isSome := by cases hk : a.kept <;> simp [hk] at q ⊢
  obtain ⟨M, t, g, -⟩ := tests_low (loads := loads) (F := F) (Q := Q) (H := H) (U := U) w.2.2.2.1.1 a.party a.dg tags
    ((univ.erase a.party).sort (· ≤ ·)) v
  have iff : (∀ ok ∈ ((univ.erase a.party).sort (· ≤ ·)).map (Finds w.2.2.2.1.1 v a.party a.dg tags), ok) ↔
      ∀ j ∈ univ.erase a.party, ν.tag (nameOf a.dg) a.dg.2 a.party j = some (tags j) := by
    simp only [List.forall_mem_map, mem_sort]
    exact forall₂_congr fun j m => (tag_iff hS I.known I.agrees e b q tags (ne_of_mem_erase m)).symm
  have nd : ¬ ν.done (nameOf a.dg, .ofNat 128 a.party) := by rw [I.done, new]; nofun
  rw [serve_map]
  erw [t]
  simp only [map_pure]
  split_ifs with ok
  swap; · exact shut g (by rw [told b q, if_neg fun z => ok (iff.2 z.2)])
  have full := full_of_tags hS I.known I.agrees e b q (iff.1 ok)
  rw [right, told b q, if_pos ⟨nd, iff.1 ok⟩, serve_map, serve_map]
  split_ifs with o
  · obtain ⟨l, m⟩ := Option.isSome_iff_exists.1 ((I.went _).1 o)
    exact .pure (.inr ⟨rfl, gone, leads, k', v', rfl, I.passes g ⟨I.fewer.1, I.fewer.2.1.trans g.cut.symm,
      fun t z => g.read _ (I.fewer.2.2.1 t z), fun z => g.late.2 (I.fewer.2.2.2 z)⟩ (fun _ _ => rfl) (I.replies hS e b q m ▸ m) full (fun _ => .inl)
      (fun _ => I.replies hS e b q) ((hL _ _ _ _ J loads _ F _ _ _ _ _ _ I.sessions).2.2.2 _ _ _ o nd fun _ => I.owes hS e b q)
      I.shared⟩)
  · obtain ⟨z, y, f⟩ := first_pass (L := L) (H := H) (U := U) hL hS I e b q hN x g o full
    erw [y]
    exact .pure (.inr ⟨rfl, f⟩)
end Graupel.Keygen.Links.Joins.Own
