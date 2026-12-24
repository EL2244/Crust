-- Counterpart under static corruption: `MoulinHelped.Proof.LinkActSmall`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkActBase
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepPut
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.OnBytes.Linking.Keep.Act
attribute [local instance] noBad
variable {G : Setup} {k : Kit G} {g : Fix'} {s : Wires G} {σ : Mach G}

theorem fell_init {pk x} : Fell k { pk := pk } ((.init, { seeds := x, pos := 0 }, {}), {}) where
  wire := rfl
  bears ρ := by simp [fl, Stand.fallen, Stand.init]
  down j := by simp [fl, Stand.fallen, Stand.init]
  lens := ⟨rfl, rfl, rfl⟩
  shown c := by simp
  told c := by simp
  pairs n c h := by simp at h
  names n c h u := by simp at u
  out c m := m.elim
  wides w m := (List.not_mem_nil m).elim
theorem firm_init {pk x} : Firm k g { pk := pk } ((.init, { seeds := x, pos := 0 }, {}), {}) where
  calm := ⟨rfl, rfl, rfl⟩
  hashes _ m := (List.not_mem_nil m).elim
  rosters _ m := (List.not_mem_nil m).elim
  made _ m := (List.not_mem_nil m).elim
  kems _ _ _ u := by simp at u
  edges := ⟨List.nodup_nil, fun _ m => (List.not_mem_nil m).elim⟩
  once _ _ _ _ m := (List.not_mem_nil m).elim
  opened _ m := (List.not_mem_nil m).elim
  names := ⟨fun _ m => (List.not_mem_nil m).elim, fun _ m => (List.not_mem_nil m).elim⟩
  firsts := ⟨fun _ m => (List.not_mem_nil m).elim, fun _ m => (List.not_mem_nil m).elim⟩
  seconds _ m := (List.not_mem_nil m).elim
  tagged _ m := (List.not_mem_nil m).elim
  recs _ m := (List.not_mem_nil m).elim
  zero _ m := (List.not_mem_nil m).elim
  places _ _ _ _ u := by simp at u
  brief _ m := (List.not_mem_nil m).elim
  pads _ m := (List.not_mem_nil m).elim
  seals _ m := (List.not_mem_nil m).elim
  sealed _ m := (List.not_mem_nil m).elim
  fell := fell_init
theorem inv_init {pk x} : Inv k g { pk := pk } ((.init, { seeds := x, pos := 0 }, {}), {}) :=
  ⟨firm_init, fun _ m => (List.not_mem_nil m).elim⟩
theorem ok_roster (ok : k.Ok) (i : Inv k g s σ) (ρ data) : Ok k g (act k (.committee ρ data)) s σ fun _ => Inv k g := by
  refine ok_get (ok_then (ok_hash _ _ i) ?_)
  rintro y s' σ₁ - ⟨e, r, -, h, -⟩; subst s'
  refine ok_need r.inv fun c => ok_set (ok_pure fun _ => ?_)
  have gr : Grows s σ₁ { s with committees := (ρ, data, y) :: s.committees } σ₁ :=
    grows_wire σ₁ (List.subset_cons_self ..) (fun _ m => m) rfl (fun _ => Iff.rfl) fun _ m => m
  refine ⟨r.inv.1.grow gr r.inv.1.calm (rosters := .inr fun x m => ?_), fun l m => rides_same r.inv gr m⟩
  have n := card_on ok.1 ρ
  rcases List.mem_cons.1 m with rfl | m
  · refine ⟨h, by rw [c.2.1]; omega, c.2.2.2.1, fun x' m' e => ?_⟩
    rcases List.mem_cons.1 m' with rfl | m'
    exacts [rfl, ((c.2.2.2.2.1 x' m').2 e.symm).elim]
  · obtain ⟨a1, a2, a3, a4⟩ := r.inv.1.rosters x m
    refine ⟨a1, a2, a3, fun x' m' e => ?_⟩
    rcases List.mem_cons.1 m' with rfl | m'
    exacts [((c.2.2.2.2.1 x m).2 e).elim, a4 x' m' e]
theorem ok_barred (fa : Facts) (ok : k.Ok) (i : Inv k g s σ) (h ct) (L : List Bytes) (y : List Bytes) {P P' : Prop}
    (f : ∀ s' : Wires G, (∃ x ∈ L, x ∈ s'.barred) → ∀ c, OpenOut s' σ (c, encode y)) :
    Ok k g (do
      need' (P' ∧ L.filter (fun x => x ∉ s.committees.map fun y => y.2.2) ≠ [] ∧ P)
      set ({ s with barred := L.filter (fun x => x ∉ s.committees.map fun y => y.2.2) ++ s.barred } : Wires G)
      down (.sec (.outside h ct y))) s σ fun _ => Inv k g := by
  refine ok_need i fun c => ok_set ?_
  have gr : Grows s σ { s with barred := L.filter (fun x => x ∉ s.committees.map fun y => y.2.2) ++ s.barred } σ :=
    grows_wire σ (fun _ m => m) (List.subset_append_right ..) rfl (fun _ => Iff.rfl) fun _ m => m
  have i' : Inv k g { s with barred := L.filter (fun x => x ∉ s.committees.map fun y => y.2.2) ++ s.barred } σ := by
    refine ⟨i.1.grow gr i.1.calm (rosters := .inr fun x m => ?_), fun l m => rides_same i gr m⟩
    obtain ⟨a1, a2, a3, a4⟩ := i.1.rosters x m
    refine ⟨a1, a2, fun u => (List.mem_append.1 u).elim (fun u => ?_) a3, a4⟩
    exact of_decide_eq_true (List.mem_filter.1 u).2 (List.mem_map_of_mem m)
  obtain ⟨x, m⟩ := List.exists_mem_of_ne_nil _ c.2.1
  exact ok_mono (ok_outside fa.openCalm ok i' (f _ ⟨x, List.mem_of_mem_filter m, List.mem_append_left _ m⟩)) fun _ _ _ _ r => r.1 ▸ r.2.inv
theorem ok_outsideAct (fa : Facts) (ok : k.Ok) (i : Inv k g s σ) (h ct y a b lo hi) :
    Ok k g (act k (.outside h ct y a b lo hi)) s σ fun _ => Inv k g := by
  rcases y with d | p
  · refine ok_get (ok_then (ok_hash "cohort" [d] i) ?_)
    rintro x _ σ₁ - ⟨rfl, r, -, u, -⟩
    exact ok_barred fa ok r.inv h ct [x] [a, b, x, lo, hi] fun s' ⟨_, m, v⟩ _ => .inl ⟨a, b, x, lo, hi, rfl, .inl ⟨d, u, List.mem_singleton.1 m ▸ v⟩⟩
  · refine ok_get (ok_then (ok_hash "task" p i) ?_)
    rintro x _ σ₁ - ⟨rfl, r, -, u, -⟩
    refine ok_barred fa ok r.inv h ct [p.getD 3 [], p.getD 6 []] [a, b, x, lo, hi] fun s' ⟨_, m, v⟩ _ =>
      .inl ⟨a, b, x, lo, hi, rfl, .inr ⟨p, u, ?_⟩⟩
    rcases List.mem_cons.1 m with rfl | m
    exacts [.inl v, .inr (List.mem_singleton.1 m ▸ v)]
theorem ok_hedge (i : Inv k g s σ) (y n) : Ok k g (act k (.hedge y n)) s σ fun _ => Inv k g :=
  ok_then (ok_idle (x := .sec (.hedge y n)) i trivial) fun _ _ _ _ r => ok_pure fun _ => r.1 ▸ r.2.1.inv
theorem ok_refused (i : Inv k g s σ) (c o) : Ok k g (act k (.refused c o)) s σ fun _ => Inv k g := by
  refine ok_get ?_
  rcases s.links[c]? with _ | l
  · exact ok_fail fun _ => i
  exact ok_need i fun _ => ok_map (ok_each (Inv k g) _ (fun x _ _ _ i =>
    ok_mono (ok_idle (x := .sec (.refused x.1 x.2)) i trivial) fun _ _ _ _ r => r.1 ▸ r.2.1.inv) i)
theorem ok_stop (i : Inv k g s σ) (c) : Ok k g (act k (.abort c)) s σ fun _ => Inv k g := by
  refine ok_get ?_
  rcases e : s.links[c]? with _ | l
  · exact ok_fail fun _ => i
  refine ok_need i fun o => ok_modify ?_
  obtain ⟨i', -, far⟩ := inv_close i e
  generalize ({ s with links := s.links.set c { l with isOpen := false } } : Wires G) = s₁ at i' far ⊢
  refine ok_then (P := fun _ s' σ' => Inv k g s' σ') (ok_down fun y σ' d _ => ?_) fun y _ _ _ r => by
    cases y; exacts [ok_fail fun _ => r, ok_pure fun _ => r]
  have R := (i.2 l (List.mem_of_getElem? e)).2
  obtain ⟨⟨d1, d2⟩, d3⟩ := d
  rcases σ' with ⟨⟨z', u⟩, μ⟩; obtain rfl : u = σ.1.2 := d1; obtain rfl := d3
  rcases ha : l.runBelow with e' | e' <;> simp only [ha, Sum.elim] at R d2
  · have M := (i.1.made _ (mem_origins (List.mem_of_getElem? e) R.2.1.2)).1
    obtain ⟨rfl, -, R⟩ := R
    obtain ⟨a, ma, w, -, -, sn, -, nu, -⟩ := R o
    obtain ⟨x, mv, sh'⟩ := d2
    obtain ⟨rfl, past⟩ := moves_stop ma mv
    have n := note_calm (x := .abort l) (y := y) i.1.calm (fun so e' he => by
      obtain rfl := Sum.inl.inj (ha.symm.trans he)
      obtain ⟨⟨y, my, b1, b2, b3, -, b5, -, b7⟩, -⟩ := sn (by
        have := List.length_pos_iff.2 fun n => by have := sh' so; obtain rfl := past n; cases this
        rw [w.2.2.1] at this; exact this)
      exact ⟨⟨y, my, b1, congrArg (·.party) b2, (b7.left ha).symm, b3, b5, congrArg (·.seeds) b2⟩, nu⟩) fun e' he a' ma' => by
      obtain rfl := Sum.inl.inj (ha.symm.trans he)
      obtain rfl := Option.some.inj (ma.symm.trans ma')
      exact ⟨w.2.1, w.1, w.2.1 ▸ M.seeds.2.2⟩
    have lt' := (List.getElem?_eq_some_iff.1 ma).1
    have h : Grows s₁ σ s₁
        (({ σ.1.1 with w := { σ.1.1.w with runs := σ.1.1.w.runs.set l.first { a with wait := none } } }, σ.1.2), σ.2.note σ.1.1 σ.1.2.1 (.abort l) y) :=
      { Grows.refl _ σ with
        runs := fun n b mb => by
          by_cases v : l.first = n
          · subst v; obtain rfl := Option.some.inj (ma.symm.trans mb)
            exact ⟨_, List.getElem?_set_self lt', rfl, rfl, fun _ u => u⟩
          · exact ⟨b, (List.getElem?_set_ne v).trans mb, rfl, rfl, fun _ u => u⟩ }
    exact ⟨i'.1.grow h ⟨i.1.calm.1, n⟩, fun l' m => (i'.2 l' m).mono i'.1 h
      (fun n u op => ⟨List.getElem?_set_ne fun v => far l' m op (by rw [u, ha, v]), rfl⟩) (fun _ _ => rfl)⟩
  · obtain ⟨rfl, rfl⟩ := d2
    have n := note_calm (x := .abort l) (y := none) i.1.calm nofun fun _ he => by rw [ha] at he; cases he
    have h : Grows s₁ σ s₁ (σ.1, σ.2.note σ.1.1 σ.1.2.1 (.abort l) none) :=
      { Grows.refl _ σ with }
    exact ⟨i'.1.grow h ⟨i.1.calm.1, n⟩, fun l' m => (i'.2 l' m).mono i'.1 h (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl)⟩
end MoulinHelped.Adaptive.OnBytes.Linking.Keep
