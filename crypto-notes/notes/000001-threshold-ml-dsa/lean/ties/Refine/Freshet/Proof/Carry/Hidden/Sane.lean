import Refine.Freshet.Proof.Carry.Hidden.Bound
/-! # The watch follows the game -/
noncomputable section
namespace Refine.Freshet.Whole.Hid
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.RangeKeys.Spec (Vals cut zeros pack numbers)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
variable [Lock] {Y : Setting}
open Frame Oracle
open _root_.RangeKeys (leaves_any leaves_map leaves_bind leaves_true)
variable {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {pub : Party Y → Bytes} {s : State Y} {t t' : Kept Y} {m : Dealing.State Y.G} {w : Watch Y}
  {κ : Fin Y.U} {l : Party Y} {y : Move Y}

/-- The watch holds the guesses, and finds what the game finds. Names differ, links bear the name of their session, and seeds and shown salts have links. -/
structure Watched (s : State Y) (t : Kept Y) (w : Watch Y) : Prop where
  (tried : w.tried = s.tried) (shown : w.shown ≤ s.shown) (live : ¬ w.dead) (found : s.found → w.found)
  (names : ∀ κ κ' x, t.hall.names κ = some x → t.hall.names κ' = some x → κ = κ')
  (named : ∀ κ i m, ∀ e ∈ ends t κ i m, t.hall.names κ = some e.1)
  (seeded : ∀ κ i, (t.notes κ i).seed.isSome → ∀ m, (ends t κ i m).isSome) (linked : ∀ κ i m b, w.shown κ i m b → (ends t κ i m).isSome)
theorem joined_facts {grp z} (h : Rel T a k s t m) (hg : s.group = some grp) (hl : l ∉ Y.C) (hz : t.hall.proc κ l = .joined z) :
    SessionRel (groupOf Y a grp) κ l (t.notes κ l) z.session ∧ t.hall.names κ = some (t.notes κ l).sid ∧ (t.notes κ l).sid.length = 64 ∧
      ∀ j, ends t κ l j = none := by
  have L := lifts h hg κ hl
  have G := Frame.good h hg κ l
  rw [hz] at L
  generalize s.hall.proc κ l = p at L G
  cases p <;> try exact L.elim
  obtain ⟨rfl, ses, seeds, nd, -⟩ := L
  have := (facts h hg κ).named l fun c => by
    have sd := G.2.2.2.2.1
    rw [← seeds, c] at sd; exact l.pos.ne sd
  exact ⟨ses, h.names ▸ this.1, this.2, fun j => Option.map_eq_none_iff.2 (Option.eq_none_iff_forall_ne_some.2 fun e he =>
    nd ((facts h hg κ).links l j e he).2.1)⟩
theorem sieved {grp z} (h : Rel T a k s t m) (hg : s.group = some grp) (hl : l ∉ Y.C) (hz : t.hall.proc κ l = .spared z) : Sieved t κ l z := by
  have L := lifts h hg κ hl
  have G := Frame.good h hg κ l
  have F := facts h hg κ
  rw [hz] at L
  generalize s.hall.proc κ l = p at L G
  cases p <;> try exact L.elim
  rename_i x
  replace G : (sparedOf x).Ok (groupOf Y a grp) := G.2.1
  replace L : SparedRel T a (groupOf Y a grp) κ l t m z (sparedOf x) := L.1
  generalize sparedOf x = x at G L
  have H := L.earlier.held
  have hs := sizes h.ok (g := groupOf Y a grp) rfl κ
  have sh : x.earlier.session.shape = shapeOf (Y.sh κ) := by rw [L.earlier.session.1]
  rw [Sieved, L.earlier.session.2, L.earlier.same.1, L.same.1, H.same.2.2.2]
  refine ⟨sh, fun i hi => ?_⟩
  have hp := G.1.2.2.1.2 i hi
  obtain ⟨j, rfl⟩ : ∃ j : Party Y, i = j + 1 := ⟨⟨i - 1, by change _ ∧ _ ≤ Y.s.n at hp; omega⟩, by dsimp only; omega⟩
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 fun c => G.1.2.2.2.2 _ hi (H.none j c).2.1
  obtain ⟨_, _, -, -, -, -, heard, -, kind⟩ := H.some j u hu
  refine ⟨j, rfl, fun b hb => ?_, fun e he => ?_, fun c => ?_⟩
  · obtain ⟨-, -, -, -, o1, o2⟩ := G.2.1.2 _ hi
    rw [Nat.add_sub_cancel, sh] at o1 o2
    rw [← hs.lots]
    rw [← List.take_append_drop ((shapeOf (Y.sh κ)).keys * (shapeOf (Y.sh κ)).spareKeys) x.sorted[j.val]!.spare] at hb
    exact (List.mem_append.1 hb).elim (fun c => (o1 b c).trans_le (by unfold Shape.lots; omega)) fun c => (o2 b (List.mem_append_left _ c)).2
  · obtain ⟨e, he', rfl⟩ := Option.mem_map.1 he
    rw [if_neg (F.links j l e he').1] at kind
    obtain ⟨-, -, -, -, -, e', he'', -, key, -⟩ := kind
    cases he''.symm.trans he'
    exact key
  · have hj : j ∈ Y.C := by
      by_contra hj
      rw [if_neg hj] at kind
      obtain ⟨-, -, -, -, -, e, he, -⟩ := kind
      rw [ends, Option.mem_def.1 he] at c; cases c
    obtain ⟨e, he, es, -⟩ := H.out.2 j
    exact ⟨_, es ▸ (F.links l j e he).2.2.2.2, H.sieved j (heard fun c => hl (c ▸ hj))⟩
theorem sane (h : Rel T a k s t m) (W : Watched s t w) : Sane a t w.shown := by
  have mem := h.members
  refine ⟨fun κ i j e he => ⟨?_, fun κ' e' he' c => W.names _ _ _ (W.named _ _ _ e' he') (c ▸ W.named _ _ _ e he)⟩, fun mb hm κ l hl => ?_⟩
  · obtain ⟨e, he', rfl⟩ := Option.mem_map.1 he
    cases hg : s.group with
    | none => rw [(h.idle hg).2.2.2.1] at he'; cases he'
    | some grp => exact ((facts h hg κ).links i j e he').2.2.2.2
  cases hg : s.group with
  | none => rw [hg, Option.mem_def.1 hm] at mem; cases mem
  | some grp =>
    rw [hg, Option.mem_def.1 hm] at mem
    cases mem
    refine ⟨fun z hz => ?_, fun z hz => sieved h hg hl hz⟩
    obtain ⟨h1, h2, h3, h4⟩ := joined_facts h hg hl hz
    refine ⟨h1, h3, h4, Bool.eq_false_iff.2 fun c => ?_, fun j b c => ?_, fun κ' j e he c => ?_⟩
    · have := W.seeded κ l c l; rw [h4] at this; cases this
    · have := W.linked κ l j b c; rw [h4] at this; cases this
    · obtain rfl := W.names _ _ _ (W.named _ _ _ e he) (c ▸ h2)
      rw [h4] at he; cases he

/-! ## One move in the game -/

/-- The guesses, the shown salts and the mark after a move. -/
def Noted (s : State Y) (y : Move Y) (s' : State Y) : Prop := s'.tried = triedBy y ++ s.tried ∧ s.shown ≤ s'.shown ∧
  (s'.found → s.found ∨ ∃ x ∈ s'.tried, Hidden s'.notes s'.shown x)
theorem host_ask {c} {P : (Said × More Y) × State Y → Prop} (still : ∀ x z, P ((none, none), { s with sound := x, broke := z }))
    (h : ∀ g R p' r said, (∀ u, said = some (.ok u) → ∃ v, r = some (.ok v)) → let p := s.hall.enter Proc.read .idle .gone κ l c
      P ((said, (closed g T a s κ l c R p p' r).1), (closed g T a s κ l c R p p' r).2)) : Leaves P (host T a k (.ask κ l c) s) := by
  rw [host]; split
  swap; · exact still s.sound s.broke
  split
  · exact still s.sound s.broke
  refine leaves_any _ fun R => ?_
  dsimp only
  generalize Refine.Nilas.Code.value _ = v
  rcases v with _ | ⟨p', r⟩
  · exact still s.sound True
  rw [Option.elim_some, closes_eq]; split
  · exact still _ s.broke
  refine leaves_bind (P := fun said => ∀ u, said = some (.ok u) → ∃ v, r = some (.ok v)) ?_ fun said hs => h _ R p' r said hs
  rcases r with _ | _ | ⟨_, _ | _⟩
  iterate 2 exact nofun
  · exact fun _ _ => ⟨_, rfl⟩
  · exact leaves_map _ fun _ _ _ => ⟨_, rfl⟩
theorem host_noted (y : Move Y) : Leaves (fun u => Noted s y u.2) (host T a k y s) := by
  have same : s.tried = [] ++ s.tried ∧ s.shown ≤ s.shown ∧ (s.found → s.found ∨ ∃ x ∈ s.tried, Hidden s.notes s.shown x) := ⟨rfl, le_rfl, .inl⟩
  cases y with
  | point z => exact same
  | parcel κ i l pc => exact same
  | enrol keys =>
    show Noted s _ _
    split
    · split <;> exact same
    · exact same
  | sign i b => rw [host]; split; exacts [leaves_map _ fun _ => same, same]
  | guess x => exact ⟨rfl, le_rfl, .imp_right fun c => ⟨x, List.mem_cons_self, c⟩⟩
  | ask κ l c =>
    refine host_ask (fun _ _ => same) fun g R p' r said _ => ?_
    unfold closed; dsimp only
    split <;> first | exact ⟨rfl, le_rfl, Or.inl⟩ | exact ⟨rfl, le_rfl, id⟩ | exact ⟨rfl, le_sup_left, Or.inl⟩
theorem host_shows {d x} (hx : (s.hall.proc κ l).read = .spared x) : Leaves (fun u => (∃ r, u.1.1 = some (.ok r)) →
    Shows κ l x (bytes d.val) ≤ u.2.shown) (host T a k (.ask κ l (.show d)) s) := by
  refine host_ask (fun _ _ => nofun) fun g R p' r said hs => ?_
  rintro p ⟨u, hu⟩
  obtain ⟨v, rfl⟩ := hs u hu
  unfold closed
  rw [show p.read = _ from hx]
  exact le_sup_right

/-! ## One move in the reduction -/

theorem relay_hall (y : Move Y) : Leaves (fun r => r.2.hall = t.hall ∧ r.2.notes = t.notes ∨ ∃ κ l c R g v, l ∉ Y.C ∧ t.members.isSome ∧
    t.hall.Admits κ c v.1 ∧ r.2 = relayed g κ l R t (t.hall.enter id .idle .gone κ l c) c v) (relay a pub y t) := by
  have same : t.hall = t.hall ∧ t.notes = t.notes := ⟨rfl, rfl⟩
  cases y with
  | point z => rw [relay]; split; exacts [leaves_map _ fun _ => .inl same, .inl same]
  | parcel κ i l pc =>
    rw [relay]; split
    · split; exacts [leaves_any _ fun _ => leaves_any _ fun _ => .inl same, .inl same]
    · exact .inl same
  | enrol keys =>
    rw [relay]; split
    · split <;> exact .inl same
    · exact .inl same
  | sign i b => rw [relay]; split; exacts [leaves_map _ fun _ => .inl same, .inl same]
  | guess x => exact .inl same
  | ask κ l c =>
    cases hm : t.members with
    | none => rw [relay, hm]; exact .inl same
    | some mb =>
      by_cases run : t.Stopped ∨ l ∈ Y.C ∨ ¬ c.Fits
      · rw [relay, hm]; dsimp only; rw [if_pos run]; exact .inl same
      rw [relay_answer hm run]
      refine leaves_any _ fun R => leaves_any _ fun v => ?_
      split
      · exact .inl same
      · exact leaves_map _ fun _ => .inr ⟨κ, l, c, R, _, v, fun c => run (.inr (.inl c)), rfl, not_not.1 ‹_›, rfl⟩
theorem leave_names {H : Hall Y Local} {c x} (ad : H.Admits κ c x) : let H' := H.leave id .gone κ l x c
    (∀ κ' z, H.names κ' = some z → H'.names κ' = some z) ∧ ((∀ κ κ' z, H.names κ = some z → H.names κ' = some z → κ = κ') →
      ∀ κ κ' z, H'.names κ = some z → H'.names κ' = some z → κ = κ') := by
  cases c <;> try exact ⟨fun _ _ => id, id⟩
  simp only [Hall.leave, id]
  split
  swap; · exact ⟨fun _ _ => id, id⟩
  cases x <;> try exact ⟨fun _ _ => id, id⟩
  refine ⟨fun κ' z c => ?_, fun inj κ₁ κ₂ z h₁ h₂ => ?_⟩
  · by_cases d : κ' = κ
    · subst d; rw [ad.2 z c]; exact update_self ..
    · exact (update_of_ne d ..).trans c
  · by_cases d₁ : κ₁ = κ <;> by_cases d₂ : κ₂ = κ
    · rw [d₁, d₂]
    · subst d₁; dsimp only at h₁ h₂; rw [update_self] at h₁; rw [update_of_ne d₂, ← h₁] at h₂; exact (ad.1 _ d₂ h₂).elim
    · subst d₂; dsimp only at h₁ h₂; rw [update_self] at h₂; rw [update_of_ne d₁, ← h₂] at h₁; exact (ad.1 _ d₁ h₁).elim
    · dsimp only at h₁ h₂; rw [update_of_ne d₁] at h₁; rw [update_of_ne d₂] at h₂; exact inj _ _ _ h₁ h₂
theorem relay_shows {d mb z} (hm : t.members = some mb) (run : ¬ (t.Stopped ∨ l ∈ Y.C ∨ ¬ (Ask.show d).Fits)) (hz : t.hall.proc κ l = .spared z)
    (ps : Passes (Y.group mb a) z (bytes d.val)) : Leaves (fun r => ∃ u, r.1.1 = some (.ok u)) (relay a pub (.ask κ l (.show d)) t) := by
  rw [relay_answer hm run]
  refine leaves_any _ fun R => ?_
  obtain ⟨u, hu⟩ := show_ok (z := filledIn t κ l z) ⟨ps.1, ps.2⟩ (shower (fun j => (t.notes κ j).links l) l)
  unfold answer
  unfold shower filledIn at hu
  dsimp only
  rw [show t.hall.enter id .idle .gone κ l (.show d) = .spared z from hz, serves, Show.under_show, hu, LawfulMonad.pure_bind,
    if_neg (not_not.2 (admits_later (c := .show d) trivial _ _))]
  exact ⟨_, rfl⟩

/-- The watch after a move that the reduction follows. -/
theorem Watched.next (W : Watched s t w) (h : Rel T a k s t m) {u v} (hu : u ∈ (Common.fixed (fun _ => ()) (host T a k y s)).support)
    (hv : v ∈ (below T a k (relay a pub y t) m).support) (e : u.1 = v.1.1) (h' : Rel T a k u.2 v.1.2 v.2) : Watched u.2 v.1.2 (w.next a y t v.1.2) := by
  obtain ⟨n1, n2, n3⟩ := Keyed.fixed_leaves _ (host_noted y) u hu
  have live : ¬ (w.next a y t v.1.2).dead := fun c => Or.elim c W.live fun c => c (sane h W)
  have shown : (w.next a y t v.1.2).shown ≤ u.2.shown := sup_le (W.shown.trans n2) fun κ' j i b c => by
    unfold opened at c
    split at c
    swap; · exact c.elim
    rename_i κ l d
    obtain ⟨mb, hm, run, z, hz, ps, sh, -⟩ := c
    obtain ⟨grp, hg⟩ : ∃ grp, s.group = some grp := by
      have := h.members; rw [Option.mem_def.1 hm] at this; exact (Option.map_eq_some_iff.1 this).imp fun _ c => c.1
    have L := lifts h hg κ fun c => run (.inr (.inl c))
    rw [hz] at L
    cases hx : (s.hall.proc κ l).read <;> rw [hx] at L <;> try exact L.elim
    refine Keyed.fixed_leaves _ (host_shows hx) u hu (e ▸ below_leaves (relay_shows hm run hz ps) v hv) _ _ _ _ ?_
    rwa [Shows, ← L.1.same.1]
  have rest : (∀ κ x, t.hall.names κ = some x → v.1.2.hall.names κ = some x) ∧
      (∀ κ κ' x, v.1.2.hall.names κ = some x → v.1.2.hall.names κ' = some x → κ = κ') ∧ ∀ κ i,
        ends v.1.2 κ i = ends t κ i ∧ (v.1.2.notes κ i).seed = (t.notes κ i).seed ∨ ∀ j, ∃ e ∈ ends v.1.2 κ i j, t.hall.names κ = some e.1 := by
    rcases below_leaves (relay_hall y) v hv with ⟨c, d⟩ | ⟨κ, l, c, R, g, x, hl, hm, ad, d⟩
    · exact ⟨c ▸ fun _ _ => id, c ▸ W.names, fun κ i => .inl ⟨by unfold ends; rw [d], by rw [d]⟩⟩
    rw [d]
    refine ⟨(leave_names ad).1, (leave_names ad).2 W.names, fun κ' i => ?_⟩
    by_cases q : Deals (t.hall.enter id .idle .gone κ l c) c x.1
    swap; · exact .inl ⟨congrFun₂ (relayed_same q).ends κ' i, (relayed_same q κ' i).2⟩
    by_cases o : (κ', i) = (κ, l)
    swap; · exact .inl ⟨by unfold ends; rw [relayed_away o], by rw [relayed_away o]⟩
    cases o
    obtain ⟨z, req, z', hz, rfl, hx⟩ := q
    obtain ⟨grp, hg⟩ : ∃ grp, s.group = some grp := by
      rw [← h.members, Option.isSome_map] at hm; exact Option.isSome_iff_exists.1 hm
    refine .inr fun j => ?_
    rw [ends, relayed_notes, hz, hx]
    exact ⟨_, rfl, (joined_facts h hg hl hz).2.1⟩
  obtain ⟨r1, r2, r3⟩ := rest
  have grow κ i j (c : (ends t κ i j).isSome) : (ends v.1.2 κ i j).isSome :=
    (r3 κ i).elim (fun d => d.1 ▸ c) fun d => let ⟨_, he, _⟩ := d j; Option.isSome_of_mem he
  refine ⟨by rw [n1, ← W.tried]; rfl, shown, live, fun c => (n3 c).elim (fun c => Or.inl (W.found c)) fun ⟨x, hx, c⟩ =>
    Or.inr ⟨live, x, by rwa [n1, ← W.tried] at hx, hidden_mono shown (h'.notes ▸ c)⟩, r2, fun κ i j e he => ?_, fun κ i c j => ?_, fun κ i j b c => ?_⟩
  · refine r1 _ _ ((r3 κ i).elim (fun d => W.named κ i j e (d.1 ▸ he)) fun d => ?_)
    obtain ⟨e', he', c⟩ := d j
    cases he'.symm.trans he
    exact c
  · exact (r3 κ i).elim (fun d => d.1 ▸ W.seeded κ i (d.2 ▸ c) j) fun d => let ⟨_, he, _⟩ := d j; Option.isSome_of_mem he
  · refine grow _ _ _ (Or.elim c (W.linked κ i j b) fun c => ?_)
    unfold opened at c
    split at c
    · obtain ⟨_, _, _, _, _, _, _, c⟩ := c; exact c
    · exact c.elim

end Refine.Freshet.Whole.Hid
