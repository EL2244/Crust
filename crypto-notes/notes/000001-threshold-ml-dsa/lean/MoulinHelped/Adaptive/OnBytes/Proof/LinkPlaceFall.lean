import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlaceFallSafe
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlaceFallCover
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlaceFallPads
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlaceEasy
/-! # The fall of a host -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Place
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common.Hop (val)
open Common (Game)
open Common.Hop (val_ret val_draw val_ask avg_le_avg fixed_bind fixed_map fixed_pure)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open Common.Hop (leaves_bind leaves_map leaves_true)
open MoulinHelped.Adaptive.OnBytes.Fast.Link
variable {G : Setup} {k : Kit G} {g : Fixed} {W : Watch G} {z : Stand G} {s s₁ : HiddenStore G} {h : Party G} {P : List (Party G)}
  {links rounds : List (Link G)}

theorem keys_ext {E E' Fx : List (Place × Stated × ℕ)} (e : E.map (·.1) = E'.map (·.1)) (a : ∀ p ∈ E, Fx.lookup p.1 = some p.2)
    (a' : ∀ p ∈ E', Fx.lookup p.1 = some p.2) : E = E' := by
  induction E generalizing E' with
  | nil => exact (List.map_eq_nil_iff.1 e.symm).symm
  | cons p E ih =>
    obtain _ | ⟨p', E'⟩ := E'
    · cases e
    simp only [List.map_cons, List.cons.injEq] at e
    have : p = p' := Prod.ext e.1 (Option.some.inj ((a p (by simp)).symm.trans (e.1 ▸ a' p' (by simp))))
    rw [this, ih e.2 (fun q m => a q (by simp [m])) fun q m => a' q (by simp [m])]
theorem Owns.mono {F F' : Finset (Party G)} {L x e} (o : Owns F' s L x e) (sub : F ⊆ F') : Owns F s L x e :=
  let ⟨y, hy, j, m, pl, q⟩ := o; ⟨y, hy, j, m, Placed.mono pl sub, q⟩
theorem Pend.mono {F F' : Finset (Party G)} {x} (o : Pend F' W x) (sub : F ⊆ F') : Pend F W x :=
  o.imp (fun ⟨e, l, a, n, b⟩ => ⟨e, l, a, fun m => n (sub m), b⟩) fun ⟨w, m, r, ⟨y, hy, a, n⟩, b⟩ => ⟨w, m, r, ⟨y, hy, a, fun m => n (sub m)⟩, b⟩
theorem mates_mono {F F' : Finset (Party G)} {l : Link G} {j} (m : j ∈ mates F' l) (sub : F ⊆ F') : j ∈ mates F l :=
  mem_erase.2 ⟨(mem_erase.1 m).1, mem_sdiff.2 ⟨(mem_sdiff.1 (mem_erase.1 m).2).1, fun q => (mem_sdiff.1 (mem_erase.1 m).2).2 (sub q)⟩⟩
theorem dmates_mono {F F' : Finset (Party G)} {l : Link G} {j} (m : j ∈ dmates F' l) (sub : F ⊆ F') : j ∈ dmates F l :=
  mem_erase.2 ⟨(mem_erase.1 m).1, mem_sdiff.2 ⟨(mem_sdiff.1 (mem_erase.1 m).2).1, fun q => (mem_sdiff.1 (mem_erase.1 m).2).2 (sub q)⟩⟩
theorem inv_fall (i : Inv W z s) {y y'} (pl : W.Places z s (.fall h P z.fallen links rounds) y') (o : FallOut s h s₁) :
    Inv (W.note z s (.fall h P z.fallen links rounds) y) (fell P z) s₁ := by
  obtain ⟨ps, ns, md, ⟨H, fx, -⟩, dis, sp, sk⟩ := o
  obtain ⟨kz, fz⟩ := fell_kept P z
  have sub : z.fallen ⊆ (fell P z).fallen := fz ▸ subset_union_left
  have gr (x y) (e : s.fixed.lookup x = some y) : s₁.fixed.lookup x = some y := by rw [fx, List.lookup_append, e]; rfl
  have pe (l : Link G) (j) : pairOf s₁ l j = pairOf s l j := by simp only [pairOf, ps]
  have i₁ : Inv W { fell P z with falls := z.falls } { s₁ with disclosed := s.disclosed, shownPairs := s.shownPairs, shownKems := s.shownKems } :=
    i.pass ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ kz rfl (by rw [show HiddenStore.pairs _ = s₁.pairs from rfl, ps]) (by rw [show HiddenStore.names _ = s₁.names from rfl, ns]) gr
      (by have := i.counted; unfold Counted at this ⊢; simp only [ns, md]; exact this) (fun _ => .inl) (List.Subset.refl _) (fun _ => .inl) ⟨rfl, rfl⟩
  refine ⟨i₁.seated, i₁.counted, i₁.seeded, Pairs.fall (F := z.fallen) i₁.pairs sub, i₁.range, i₁.seeds, fun c m => ?_, i₁.named, i₁.dith,
    fun x e o => i₁.owned x e (Owns.mono (F := z.fallen) o sub), fun c m => ?_, fun y hy n c m => ?_, ?_,
    fun y hy j mj p a b f d => i₁.lates y hy j mj (Placed.mono p sub) a b f d, ?_, i₁.ties,
    fun x e o => i₁.powned x e (POwns.mono o sub), fun l ml => ⟨(i₁.sealed l ml).1, (i₁.sealed l ml).2.1.trans sub, (i₁.sealed l ml).2.2⟩, i₁.wides⟩
  · rcases dis c m with m | m
    · exact (i₁.shown c m).imp_left fun q => Set.mem_union_left _ q
    · exact .inl (Set.mem_union_right _ m)
  · rw [sk, List.mem_append]; exact (sp c m).imp_left (i.sub c)
  · rintro (q | q)
    · exact i.quiet y hy (fun w => n (sub w)) c m q
    · exact ((pl.2.2.2.2 y hy).2 (fz ▸ n) c q).1 m
  · refine ⟨i.pads.len, fun l ml lf j mj => ?_, fun l ml lf l' ml' lf' j mj j' mj' e => ?_, i.pads.real, fun l ml j mj => ps ▸ i.pads.range l ml j mj⟩
    · obtain ⟨⟨c, pc, nk⟩, nd⟩ := i.pads.hid l ml (fun m => lf (sub m)) j (mates_mono mj sub)
      obtain ⟨y, my, rfl⟩ := List.mem_map.1 ml
      refine ⟨⟨c, (pe _ _).trans pc, fun q => ?_⟩, nd⟩
      rw [sk, List.mem_append] at q
      exact q.elim nk fun q => (pl.2.1 y my (fz ▸ lf) j (fz ▸ mj) c q) pc
    · rw [pe, pe]
      exact i.pads.twins l ml (fun m => lf (sub m)) l' ml' (fun m => lf' (sub m)) j (mates_mono mj sub) j' (mates_mono mj' sub) e
  · intro l ml
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := i.seals l ml
    refine ⟨a1, a2, a3, a4, fun lf j mj => ?_, fun j mj => (pe _ _).symm ▸ a6 j mj⟩
    obtain ⟨c, pc, nk⟩ := a5 (fun m => lf (sub m)) j (dmates_mono mj sub)
    refine ⟨c, (pe _ _).trans pc, fun q => ?_⟩
    rw [sk, List.mem_append] at q
    refine q.elim nk fun q => ?_
    obtain ⟨-, lsub, y, hy, -, y2, -, -, all⟩ := i.sealed l ml
    obtain ⟨mo, na, pe'⟩ := all j (dmates_mono mj (lsub.trans sub))
    have pl' : Placed (fell P z).fallen y.2.2 j := ⟨na, (mem_sdiff.1 (mem_erase.1 mj).2).2, y2 ▸ lf⟩
    exact ((pl.2.2.2.2 y hy).1 j mo (fz ▸ pl')).1 c q (pe'.trans pc)
theorem core_fall {s' μ} (i : Inv W z s) (c : CoreAt W z.fallen s (s, s', μ)) {y y'} (pl : W.Places z s (.fall h P z.fallen links rounds) y')
    (st : W.Steps z (.fall h P z.fallen links rounds)) (o : FallOut s h s₁) {T} (m : T ∈ μ.support) {Sh}
    (sf : ShiftFacts s s' s₁ (Seals z.fallen s W.seals) (Seals (z.fallen ∪ P.toFinset) s W.seals) Sh) :
    CoreAt (W.note z s (.fall h P z.fallen links rounds) y) (fell P z).fallen s₁
      (s₁, { s₁ with fixed := Sh ++ s'.fixed ++ (told s z.fallen links (rowed T rounds (helds P z)) ++ roundTold s z.fallen rounds (rowed T rounds (helds P z))) ++
        s₁.fixed.drop s.fixed.length }, μ) := by
  obtain ⟨ps, ns, -, ⟨H, fx, hd⟩, dis, sp, sk⟩ := o
  have stb : Stable s s₁ W.firsts := .of_eq ps ns
  have sub : z.fallen ⊆ z.fallen ∪ P.toFinset := subset_union_left
  have ky : (rowed T rounds (helds P z)).map (·.1) = P := by rw [rowed, List.map_map]; exact helds_keys P z
  have er : rounds = W.pads.map (·.1) := pl.1
  rw [(fell_kept P z).2, show s₁.fixed.drop s.fixed.length = H by rw [fx, List.drop_left]]
  show Core (Seals _ s₁ W.seals) _ (keysOf W) (Owners _ s₁ W.firsts (POwns _ s₁ (W.pads.map (·.1))))
    (fun x => ((Pts s₁ W.firsts x ∨ Samp W x) ∨ ∃ e, POwns ∅ s₁ (W.pads.map (·.1)) x e) ∨ ∃ q, Seals ∅ s₁ W.seals x q) (Pend _ W) _
  unfold Owners
  rw [powns_eq ps, powns_eq ps, seals_eq ps, seals_eq ps, stb.owns, stb.pts]
  refine Core.fall' c sub sf.agree (fun p mp => (List.mem_append.1 mp).elim (told_agrees i c pl st m p) (round_agrees i c er m p)) fx hd
    (fun x e (q : Owners (z.fallen ∪ P.toFinset) s W.firsts (POwns (z.fallen ∪ P.toFinset) s (W.pads.map (·.1))) x e) =>
      q.imp (fun q => Owns.mono q sub) fun q => POwns.mono q sub) (fun x (q : Pend (z.fallen ∪ P.toFinset) W x) => Pend.mono q sub) ?_ ?_ (fun p q w => ?_) sf.apart sf.cover
    (fun p q w => .inr ?_) (fun p q w hd' => ?_)
  · rintro x e (⟨y, hy, j, mj, p, d, q⟩ | ⟨l, ml, i1, j, mj, hh, rfl, rfl⟩) a b
    · refine .inl ⟨y, hy, j, mj, ⟨p.1, ?_⟩, d, q⟩
      rcases d with ⟨u, v⟩ | ⟨u, v⟩
      exacts [⟨v ▸ b, u ▸ a⟩, ⟨u ▸ a, v ▸ b⟩]
    · refine .inr ⟨l, ml, ?_, j, mem_erase.2 ⟨(mem_erase.1 mj).1, mem_sdiff.2 ⟨(mem_sdiff.1 (mem_erase.1 mj).2).1, ?_⟩⟩, hh, rfl, rfl⟩
      all_goals simp only [pent] at a b
      all_goals rcases le_total l.party j with u | u
      all_goals simp only [min_eq_left u, max_eq_right u, min_eq_right u, max_eq_left u] at a b
      all_goals first | exact a | exact b
  · intro x ns q n
    rcases q with ⟨e, q | q⟩ | q
    · refine (told_covers i pl st ky (.inl ⟨e, q⟩)).elim (fun w => .inl (List.map_append .. ▸ List.mem_append_left _ w)) fun ⟨a, b, q⟩ => .inr ⟨?_, ?_⟩
      · rintro (⟨u, v⟩ | ⟨u, v⟩)
        exacts [(dis _ v).elim (fun w => n (.inl ⟨u, w⟩)) (a u), (sp _ v).elim (fun w => n (.inr ⟨u, w⟩)) (b u)]
      · exact q.imp (fun ⟨e, q⟩ => ⟨e, .inl q⟩) id
    · by_cases w : POwns (z.fallen ∪ P.toFinset) s (W.pads.map (·.1)) x e
      · refine .inr ⟨?_, .inl ⟨e, .inr w⟩⟩
        obtain ⟨l, ml, i1, j, mj, hh, rfl, rfl⟩ := w
        obtain ⟨⟨cc, pc, -⟩, -⟩ := i.pads.hid l ml (fun m => i1 (sub m)) j (mates_mono mj sub)
        obtain ⟨y, my, rfl⟩ := List.mem_map.1 ml
        have pp : (ppt s y.1 j hh).2.1 = cc := by simp [ppt, pc]
        have p1 : (ppt s y.1 j hh).1 = 1 := rfl
        rintro (⟨u, -⟩ | ⟨-, v⟩)
        · rw [p1] at u; exact absurd u (by decide)
        · rw [pp] at v
          exact (sp _ v).elim (fun w' => n (.inr ⟨p1, pp ▸ w'⟩)) fun w' => pl.2.1 y my i1 j mj cc w' pc
      · exact .inl (List.map_append .. ▸ List.mem_append_right _ (round_covers i er q w fun j jP => by
          rw [lookup_some, ky]; exact jP))
    · refine (told_covers i pl st ky (.inr q)).elim (fun w => .inl (List.map_append .. ▸ List.mem_append_left _ w)) fun ⟨a, b, q⟩ => .inr ⟨?_, ?_⟩
      · rintro (⟨u, v⟩ | ⟨u, v⟩)
        exacts [(dis _ v).elim (fun w => n (.inl ⟨u, w⟩)) (a u), (sp _ v).elim (fun w => n (.inr ⟨u, w⟩)) (b u)]
      · exact q.imp (fun ⟨e, q⟩ => ⟨e, .inl q⟩) id
  · obtain ⟨l, ml, i1, j, mj, hh, rfl, rfl⟩ := w
    exact ⟨l, ml, fun m => i1 (sub m), j, mem_erase.2 ⟨(mem_erase.1 mj).1, mem_sdiff.2 ⟨(mem_sdiff.1 (mem_erase.1 mj).2).1, fun m => (mem_sdiff.1 (mem_erase.1 mj).2).2 (sub m)⟩⟩, hh, rfl, rfl⟩
  · obtain ⟨l, ml, i1, j, mj, hh, rfl, rfl⟩ := w
    exact ⟨_, l, ml, notMem_empty _, j, mem_erase.2 ⟨(mem_erase.1 mj).1, mem_sdiff.2 ⟨(mem_sdiff.1 (mem_erase.1 mj).2).1, notMem_empty _⟩⟩, hh, rfl, rfl⟩
  · obtain ⟨⟨-, lab, -⟩, -⟩ := c.shift p q w
    exact label_off (v := "pad") (m := ["pair", "run", "source"]) (by decide) (by decide) (by decide) (lab ▸ hd'.2)
/-- The pads that the vault passes at a fall over the rows Y. -/
def padsAtFall (F : Finset (Party G)) (links rounds : List (Link G)) (Y : List (Party G × Held G)) : List Pad :=
  (links.map (·.fixes F Y)).flatMap (·.2) ++ rounds.flatMap (·.roundFixes F Y)
/-- A pad without its draws. -/
def shape (x : Pad) : ℕ × List Bytes × Bool × Bool := (x.1, x.2.1, x.2.2.1, x.2.2.2.2)
theorem pads_keys_cons {s₀ : HiddenStore G} (a b : Pad) (e : shape a = shape b) :
    ((if a.2.2.2.2 then [] else [a]).flatMap fun x : Pad => (s₀.pairs.getD x.1 (.inr [])).getLeft?.toList.map fun c =>
        ((1 : Fin 4), c, label "pad", encode (x.2.1 ++ [le 8 (modulus x.2.2.1)]))) =
      ((if b.2.2.2.2 then [] else [b]).flatMap fun x : Pad => (s₀.pairs.getD x.1 (.inr [])).getLeft?.toList.map fun c =>
        ((1 : Fin 4), c, label "pad", encode (x.2.1 ++ [le 8 (modulus x.2.2.1)]))) := by
  obtain ⟨n, y, h, v, f⟩ := a; obtain ⟨n', y', h', v', f'⟩ := b
  simp only [shape, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  cases f <;> simp
theorem stated_pads_keys {s₀ : HiddenStore G} : ∀ {A B : List Pad}, A.map shape = B.map shape →
    ((A.filter (!·.2.2.2.2)).flatMap fun x : Pad => (s₀.pairs.getD x.1 (.inr [])).getLeft?.toList.map fun c =>
        ((1 : Fin 4), c, label "pad", encode (x.2.1 ++ [le 8 (modulus x.2.2.1)]))) =
      ((B.filter (!·.2.2.2.2)).flatMap fun x : Pad => (s₀.pairs.getD x.1 (.inr [])).getLeft?.toList.map fun c =>
        ((1 : Fin 4), c, label "pad", encode (x.2.1 ++ [le 8 (modulus x.2.2.1)])))
  | [], [], _ => rfl
  | [], _ :: _, e => by cases e
  | _ :: _, [], e => by cases e
  | a :: A, b :: B, e => by
    simp only [List.map_cons, List.cons.injEq] at e
    have ih := stated_pads_keys (s₀ := s₀) e.2
    have hf : a.2.2.2.2 = b.2.2.2.2 := congrArg (·.2.2.2) e.1
    rw [List.filter_cons, List.filter_cons, hf]
    cases q : b.2.2.2.2
    · simp only [Bool.not_false, if_true, List.flatMap_cons, ih]
      have := pads_keys_cons (s₀ := s₀) a b e.1
      rw [hf, q] at this
      simpa using this
    · simpa using ih
theorem stated_keys (set : List (ℕ × Disclosure)) {A B : List Pad} (e : A.map shape = B.map shape) :
    (s.stated set A).map (·.1) = (s.stated set B).map (·.1) := by
  simp only [HiddenStore.stated, List.map_append, List.map_flatMap, List.map_map]
  congr 1
  have := stated_pads_keys (s₀ := s) e
  simp only [List.flatMap_map] at this ⊢
  convert this using 2 <;> rfl
theorem shifted_keys {s₀ : HiddenStore G} : ∀ {A B : List Pad}, A.map shape = B.map shape → (s₀.shifted A).map (·.1) = (s₀.shifted B).map (·.1)
  | [], [], _ => rfl
  | [], _ :: _, e => by cases e
  | _ :: _, [], e => by cases e
  | a :: A, b :: B, e => by
    simp only [List.map_cons, List.cons.injEq] at e
    have ih := shifted_keys (s₀ := s₀) e.2
    obtain ⟨n, y, h, v, f⟩ := a; obtain ⟨n', y', h', v', f'⟩ := b
    obtain ⟨e1, -⟩ := e
    simp only [shape, Prod.mk.injEq] at e1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e1
    unfold HiddenStore.shifted at ih ⊢
    cases f
    · simpa using ih
    · simp only [List.filter_cons, decide_true, if_true, List.filterMap_cons]
      cases (s₀.pairs.getD n (.inr [])).getLeft? with
      | none => simpa using ih
      | some c =>
        simp only [Option.bind_some]
        cases hq : List.lookup ((1 : Fin 4), c, label "pad", encode (y ++ [le 8 (modulus h)])) s₀.fixed with
        | none => simpa [hq] using ih
        | some w =>
          obtain ⟨st, k⟩ := w
          cases st <;> simpa [hq] using ih
theorem elim_shape {p q : Option (PairStreams × PairStreams)} (h : p.isSome = q.isSome) (g : PairStreams × PairStreams → List Pad)
    (sg : ∀ a b, (g a).map shape = (g b).map shape) : (p.elim [] g).map shape = (q.elim [] g).map shape := by
  cases p <;> cases q
  · rfl
  · cases h
  · cases h
  · exact sg _ _
theorem rowed_some (T T' : Tabs G) (R : List (Link G)) (H : List (Party G × Held G)) (a b : Party G) (d : Transcript G) :
    (((rowed T R H).lookup a).bind fun y => (y.pads.lookup d).map (· b)).isSome = (((rowed T' R H).lookup a).bind fun y => (y.pads.lookup d).map (· b)).isSome := by
  rw [lookup_rowed, lookup_rowed]
  cases H.lookup a with
  | none => rfl
  | some y =>
    simp only [Option.map_some, Option.bind_some, Option.isSome_map]
    rw [Bool.eq_iff_iff, lookup_some, lookup_some]
    simp [Linking.padsOf, List.map_map, Function.comp_def]
theorem round_shape (l : Link G) (F) (T T' : Tabs G) (R : List (Link G)) (H : List (Party G × Held G)) :
    (l.roundFixes F (rowed T R H)).map shape = (l.roundFixes F (rowed T' R H)).map shape := by
  simp only [Link.roundFixes, List.map_flatMap]
  refine List.flatMap_congr fun o _ => elim_shape ?_ _ fun a b => by simp [Link.padsAt, shape]
  rw [Option.isSome_or, Option.isSome_or, Option.isSome_map, Option.isSome_map, rowed_some T T' R H, rowed_some T T' R H]
theorem fixes_shape (l : Link G) (F) (T T' : Tabs G) (R : List (Link G)) (H : List (Party G × Held G)) :
    (l.fixes F (rowed T R H)).2.map shape = (l.fixes F (rowed T' R H)).2.map shape := by
  unfold Link.fixes
  cases l.rid with
  | none => rfl
  | some I =>
    have e : (rowed T R H).map (·.1) = (rowed T' R H).map (·.1) := by simp [rowed, List.map_map, Function.comp_def]
    have r : (Link.rows { l with task := I.1 } I F (rowed T R H)).map (·.1) = (Link.rows { l with task := I.1 } I F (rowed T' R H)).map (·.1) := by
      rw [rows_eq, rows_eq, e]
    simp only [Option.elim, List.map_flatMap]
    refine flat_keys r fun o x y => ?_
    simp only [List.map_append, Link.padsAt]
    split_ifs <;> simp [shape]
theorem pads_shape (F : Finset (Party G)) (T T' : Tabs G) (H : List (Party G × Held G)) :
    (padsAtFall F links rounds (rowed T rounds H)).map shape = (padsAtFall F links rounds (rowed T' rounds H)).map shape := by
  simp only [padsAtFall, List.map_append, List.map_flatMap, List.flatMap_map]
  congr 1
  · exact List.flatMap_congr fun l _ => fixes_shape l F T T' rounds H
  · exact List.flatMap_congr fun l _ => round_shape l F T T' rounds H
theorem find_first {l : Link G} {Q : List (Link G)} (ml : l ∈ Q) (uq : ∀ l' ∈ Q, l'.first = l.first → l' = l) :
    Q.find? (·.first = l.first) = some l := by
  obtain ⟨l₃, h₃⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun x : Link G => decide (x.first = l.first))).2 ⟨l, ml, decide_eq_true rfl⟩)
  have m₃ := List.mem_of_find?_eq_some h₃
  have e₃ : l₃.first = l.first := by simpa using List.find?_some h₃
  rw [h₃, uq l₃ m₃ e₃]
theorem part_after (t : Task G) (j : Party G) : t.afterCommit.part j = t.part j := by
  unfold Task.afterCommit
  split <;> rfl
theorem part_plain {t : Task G} (h : t.receivers = ∅) (j : Party G) : t.part j = le 1 (G.point j) := by
  simp [Task.part, Task.number, h]
/-- The point of a deposit's pad on the context y, under pair key c. -/
def ctxAt (c : ℕ) (y : Bytes) (a b : Party G) (h : Bool) : Place :=
  (1, c, label "pad", encode ([y, le 1 (G.point (min a b)), le 1 (G.point (max a b))] ++ [le 8 (modulus h)]))
theorem cpt_eq {l : Link G} {j c f y} (nw : l.task.receivers = ∅) (pc : pairOf s l j = some (.inl c)) : cpt s l j f y = ctxAt c y l.party j f := by
  simp only [cpt, ctxAt, pc, Option.bind_some, Sum.getLeft?_inl, Option.getD_some, part_plain nw]
theorem mem_shifted {pads : List Pad} {p} : p ∈ s.shifted pads ↔ ∃ x ∈ pads, x.2.2.2.2 = true ∧ ∃ c n u i, s.pairs[x.1]? = some (.inl c) ∧
    s.fixed.lookup (1, c, label "pad", encode (x.2.1 ++ [le 8 (modulus x.2.2.1)])) = some (.draws n u, i) ∧
    p = ((1, c, label "pad", encode (x.2.1 ++ [le 8 (modulus x.2.2.1)])), .draws n fun i => (u i + x.2.2.2.1 i) % n, 0) := by
  simp only [HiddenStore.shifted, List.mem_filterMap, List.mem_filter, Option.bind_eq_some_iff, left_getD]
  constructor
  · rintro ⟨⟨n, y, f, v, b⟩, ⟨m, fl⟩, c, hc, e⟩
    refine ⟨_, m, fl, c, ?_⟩
    dsimp only at e ⊢
    split at e
    · next q => exact ⟨_, _, _, hc, q, (Option.some.inj e).symm⟩
    · cases e
  · rintro ⟨⟨n, y, f, v, b⟩, m, fl, c, n', u, i, hc, q, rfl⟩
    exact ⟨_, ⟨m, fl⟩, c, hc, by dsimp only at q ⊢; rw [q]⟩
theorem mem_flagged {F Y} {x : Pad} : x ∈ padsAtFall F links rounds Y ∧ x.2.2.2.2 = true ↔ ∃ l ∈ links, ∃ I, l.rid = some I ∧ l.ctx ≠ [] ∧
    ∃ o A f, (o, A) ∈ (back l I).rows I F Y ∧ x = (l.keys o, [l.ctx, I.1.part (min l.party o), I.1.part (max l.party o)], f,
      halfOf f ((if l.party < o then A.1 else A.2) .online), true) := by
  constructor
  · rintro ⟨m, fl⟩
    rcases List.mem_append.1 m with m | m
    · obtain ⟨_, m₁, m₂⟩ := List.mem_flatMap.1 m
      obtain ⟨l, ml, rfl⟩ := List.mem_map.1 m₁
      rw [fixes_eq] at m₂
      rcases hI : l.rid with _ | I <;> rw [hI] at m₂
      · cases m₂
      obtain ⟨⟨o, A⟩, mo, q⟩ := List.mem_flatMap.1 m₂
      rcases List.mem_append.1 q with q | q
      · rcases List.mem_append.1 q with q | q <;> simp only [Link.padsAt, List.mem_cons, List.not_mem_nil, or_false] at q <;>
          rcases q with rfl | rfl <;> cases fl
      · split_ifs at q with e u
        · cases q
        all_goals
          simp only [Link.padsAt, List.mem_cons, List.not_mem_nil, or_false] at q
          rcases q with rfl | rfl
          exacts [⟨l, ml, I, hI, e, o, A, false, mo, by simp only [u, if_true, if_false]; rfl⟩, ⟨l, ml, I, hI, e, o, A, true, mo, by simp only [u, if_true, if_false]; rfl⟩]
    · obtain ⟨l, -, q⟩ := List.mem_flatMap.1 m
      obtain ⟨o, -, q⟩ := List.mem_flatMap.1 q
      generalize Option.or _ _ = r at q
      rcases r with _ | ⟨a, b⟩
      · cases q
      · simp only [Option.elim, Link.padsAt, List.mem_cons, List.not_mem_nil, or_false] at q
        rcases q with rfl | rfl <;> cases fl
  · rintro ⟨l, ml, I, hI, e, o, A, f, mo, rfl⟩
    refine ⟨List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem ml, ?_⟩), rfl⟩
    rw [fixes_eq, hI]
    refine List.mem_flatMap.2 ⟨(o, A), mo, List.mem_append_right _ ?_⟩
    rw [if_neg e]
    cases f
    exacts [.head _, .tail _ (.head _)]
/-- What a shifted pad of a fall is. -/
theorem shift_of {s' : HiddenStore G} (same : s'.pairs = s.pairs) (i : Inv W z s) {y'} (pl : W.Places z s (.fall h P z.fallen links rounds) y') {T p}
    (mp : p ∈ s'.shifted (padsAtFall z.fallen links rounds (rowed T rounds (helds P z)))) :
    ∃ y ∈ W.firsts, ∃ l ∈ W.seals, l.first = y.1 ∧ ∃ o ∈ others y.2.2, Placed z.fallen y.2.2 o ∧ (y.2.2.party ∈ P ∨ o ∈ P) ∧ ∃ c f n u k,
      pairOf s y.2.2 o = some (.inl c) ∧ s'.fixed.lookup (ctxAt c l.ctx y.2.2.party o f) = some (.draws n u, k) ∧
      p = (ctxAt c l.ctx y.2.2.party o f, .draws n fun e => (u e + valE T (y.2.1, min y.2.2.party o, max y.2.2.party o, .online, f) e) % n, 0) := by
  obtain ⟨x, mx, fl, c, n, u, k, hc, q, rfl⟩ := mem_shifted.1 mp
  obtain ⟨l', ml', I, hI, ne, o, A, f, mo, rfl⟩ := mem_flagged.1 ⟨mx, fl⟩
  obtain ⟨y, hy, lt⟩ := pl.2.2.2.1 l' ml' (by rw [hI]; rfl)
  obtain rfl : I = y.2.1 := Option.some.inj (hI.symm.trans lt.2.1)
  obtain ⟨b1, b2, -, -⟩ := Later.back (s := s) lt
  obtain ⟨-, -, l3, l4, -, l6, -, -, -, -, -, -, lc⟩ := lt
  obtain ⟨l, hl⟩ : ∃ l, W.seals.find? (·.first = y.1) = some l := by
    refine Option.ne_none_iff_exists'.1 fun e => ne ?_
    rw [lc, e]; rfl
  have ml := List.mem_of_find?_eq_some hl
  have e1 : l.first = y.1 := by simpa using List.find?_some hl
  have ec : l'.ctx = l.ctx := by rw [lc, hl]; rfl
  obtain ⟨-, -, y₀, hy₀, f0, -, -, ⟨-, nw, -⟩, -⟩ := i.sealed l ml
  obtain rfl := (i.pairs.2 y₀ hy₀ y hy).1 (f0.trans e1)
  have fit := i.pairs.1 y₀ hy
  obtain ⟨m₁, p₁, row⟩ := mem_rows.1 mo
  rw [b1] at m₁; rw [b2] at p₁
  have io : In y₀.2.1.1 o := fit.1 ▸ ((mem_others fit.2.1).1 m₁).2
  have ii : In y₀.2.1.1 l'.party := fit.1 ▸ l4 ▸ fit.2.2.2
  have hA : A = (tab T y₀.2.1 l'.party o, tab T y₀.2.1 o l'.party) ∧ (l'.party ∈ P ∨ o ∈ P) := by
    simp only [lookup_rowed, Option.map_map, show (back l' y₀.2.1).party = l'.party from rfl] at row
    rcases Option.or_eq_some_iff.1 row with q | ⟨-, q⟩ <;> obtain ⟨_, w, rfl⟩ := Option.map_eq_some_iff.1 q
    · exact ⟨rows_at T ⟨real_of (i.pads.real y₀ hy), ii⟩ o, .inl (helds_keys P z ▸ (lookup_some ..).1 (by rw [w]; rfl))⟩
    · exact ⟨congrArg Prod.swap (rows_at T ⟨real_of (i.pads.real y₀ hy), io⟩ l'.party), .inr (helds_keys P z ▸ (lookup_some ..).1 (by rw [w]; rfl))⟩
  have nw' : y₀.2.1.1.receivers = ∅ := l3 ▸ nw
  have val : halfOf f ((if l'.party < o then A.1 else A.2) .online) = valE T (y₀.2.1, min l'.party o, max l'.party o, .online, f) := by
    rw [hA.1]; unfold valE valT
    split_ifs with lt
    · rw [min_eq_left lt.le, max_eq_right lt.le]
    · rw [min_eq_right (not_lt.1 lt), max_eq_left (not_lt.1 lt)]
  dsimp only at hc q ⊢
  rw [val, part_plain nw', part_plain nw', ec, l4]
  rw [part_plain nw', part_plain nw', ec, l4] at q
  exact ⟨y₀, hy, l, ml, e1, o, m₁, p₁, l4 ▸ hA.2, c, f, n, u, k, by rw [pairOf, ← l6, ← same]; exact hc, q, rfl⟩
theorem ctx_enc {c c' : ℕ} {y y' : Bytes} {a b a' b' : Party G} {f f'} (hG : G.Ok) (r : y.length = 64) (e : ctxAt c y a b f = ctxAt c' y' a' b' f') :
    c = c' ∧ y = y' ∧ G.point (min a b) = G.point (min a' b') ∧ G.point (max a b) = G.point (max a' b') ∧ f = f' := by
  simp only [ctxAt, Prod.mk.injEq, true_and] at e
  have := Byte.encode_inj _ _ ((Byte.encode_length_le _ fun p m => Byte.small_lt (by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl <;> first | omega | simp [Byte.le_length])).trans_lt
    (Byte.small_lt (by simp [Byte.le_length]; omega))) e.2
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at this
  have le' (x x' : Party G) (q : le 1 (G.point x) = le 1 (G.point x')) : G.point x = G.point x' :=
    Byte.le_inj (by have := point_le hG x; omega) (by have := point_le hG x'; omega) q
  exact ⟨e.1, this.1, le' _ _ this.2.1, le' _ _ this.2.2.1, modulus_inj this.2.2.2⟩
theorem cpt_any (s : HiddenStore G) {l : Link G} (j f y) (nw : l.task.receivers = ∅) : ∃ c, cpt s l j f y = ctxAt c y l.party j f :=
  ⟨_, by simp only [cpt, ctxAt, part_plain nw]; rfl⟩
theorem shift_agrees (hG : G.Ok) {s' μ} (i : Inv W z s) (c : CoreAt W z.fallen s (s, s', μ)) {y'} (pl : W.Places z s (.fall h P z.fallen links rounds) y')
    {T} (m : T ∈ μ.support) :
    ∀ p ∈ s'.shifted (padsAtFall z.fallen links rounds (rowed T rounds (helds P z))), s.fixed.lookup p.1 = some p.2 := by
  intro p mp
  obtain ⟨y, hy, l, ml, e1, o, mo, pd, -, cc, f, n, u, k, pc, q, rfl⟩ := shift_of (show s'.pairs = s.pairs from congrArg (·.pairs) c.same) i pl mp
  obtain ⟨-, lsub, y₀, hy₀, f0, y2, y3, ⟨nw, nw', ok, seat⟩, all⟩ := i.sealed l ml
  obtain rfl := (i.pairs.2 y₀ hy₀ y hy).1 (f0.trans e1)
  have fit := i.pairs.1 y₀ hy
  obtain ⟨one, io⟩ := (mem_others fit.2.1).1 mo
  have so := i.seals l ml
  dsimp only
  by_cases ho : o ∈ l.task.parties
  · have md : o ∈ dmates z.fallen l := mem_erase.2 ⟨y2 ▸ one, mem_sdiff.2 ⟨ho, pd.2.1⟩⟩
    have pc' : pairOf s l o = some (.inl cc) := (all o (dmates_mono md lsub)).2.2 ▸ pc
    have S : Seals z.fallen s W.seals (ctxAt cc l.ctx y₀.2.2.party o f) (ctxAt cc l.sid y₀.2.2.party o f) :=
      ⟨l, ml, y2 ▸ pd.2.2, o, md, f, by rw [cpt_eq nw pc', y2], by rw [cpt_eq nw pc', y2]⟩
    obtain ⟨-, ⟨-, b⟩ | ⟨f', w, v, a, b, d⟩⟩ := c.shift _ _ S
    · exact absurd (q.symm.trans b) nofun
    have ow : Owns z.fallen s W.firsts (ctxAt cc l.sid y₀.2.2.party o f) (y₀.2.1, min y₀.2.2.party o, max y₀.2.2.party o, .online, f) :=
      ⟨y₀, hy, o, mo, pd, by
        rcases le_total y₀.2.2.party o with t | t
        exacts [.inl ⟨min_eq_left t, max_eq_right t⟩, .inr ⟨min_eq_right t, max_eq_left t⟩], rfl, by
        simp only [pt, ptOf, pc, if_true, ctxAt, part_plain nw', y3]; rfl⟩
    obtain ⟨v', e', hv⟩ := c.held _ _ _ (.inl ow) d.1
    have e₂ := q.symm.trans b.1
    simp only [Option.some.injEq, Prod.mk.injEq, Stated.draws.injEq] at e' e₂
    obtain ⟨⟨rfl, rfl⟩, -⟩ := e₂
    rw [a.1, hv T m, ← e'.1.2]; rfl
  · have no (F' q') : ¬ Seals F' s W.seals (ctxAt cc l.ctx y₀.2.2.party o f) q' := by
      rintro ⟨l₃, m₃, -, j₃, mj₃, f₃, e, -⟩
      obtain ⟨-, -, -, -, -, -, -, ⟨nw₃, -, -, seat₃⟩, -⟩ := i.sealed l₃ m₃
      obtain ⟨c₃, e₃⟩ := cpt_any s j₃ f₃ l₃.ctx nw₃
      obtain ⟨-, a1, a2, a3, -⟩ := ctx_enc hG so.1 (e.trans e₃)
      have tt := (so.2.2.2.1 l₃ m₃ a1.symm).2
      have in₃ : j₃ ∈ l.task.parties := tt ▸ (mem_sdiff.1 (mem_of_mem_erase mj₃)).1
      have in₄ : l₃.party ∈ l.task.parties := tt ▸ seat₃
      have old (a) (x : In y₀.2.2.task a) : a ∈ y₀.2.2.task.parties := (mem_union.1 x).resolve_right (by rw [nw']; exact notMem_empty _)
      have cm : y₀.2.2.task.committee = l.task.committee := by
        have u1 := old_subset fit.2.1 (old _ fit.2.2.2); have u2 := old_subset ok (y2 ▸ seat : y₀.2.2.party ∈ l.task.parties)
        simp only [Setup.members, mem_filter] at u1 u2; exact u1.2.symm.trans u2.2
      have key (a) (ma : a ∈ l.task.parties) (e : G.point o = G.point a) : False :=
        ho ((point_injOn hG _ (cm ▸ old_subset fit.2.1 (old o io)) (old_subset ok ma) e : o = a) ▸ ma)
      have mn : min l₃.party j₃ ∈ l.task.parties := by rcases min_choice l₃.party j₃ with t | t <;> rw [t] <;> assumption
      have mx : max l₃.party j₃ ∈ l.task.parties := by rcases max_choice l₃.party j₃ with t | t <;> rw [t] <;> assumption
      rcases le_total y₀.2.2.party o with t | t
      exacts [key _ mx (by rwa [max_eq_right t] at a3), key _ mn (by rwa [min_eq_right t] at a2)]
    have eq : s'.fixed.lookup _ = s.fixed.lookup _ := (c.look _ (no _)).resolve_right fun w => absurd (q.symm.trans w.1) nofun
    rcases c.used _ (by rw [show s.fixed.lookup _ = _ from eq.symm.trans q]; rfl) with ((((⟨y', hy', j', -, a, b, v, f', -, w⟩ | w) | ⟨_, l₂, m₂, -, j₂, -, h₂, w, -⟩) | ⟨_, w⟩) | w | ⟨_, w⟩)
    · rcases pt_cases w with ⟨-, c', -, e⟩ | ⟨-, c', w, -, -, e⟩ <;> simp only [ctxAt, Prod.mk.injEq, ← part_plain nw] at e
      · exact (so.2.1 y' hy' (enc_pad so.1 e.2.2.2).1).elim
      · exact absurd e.1 (by decide)
    · rcases w with w | ⟨_, -, w⟩ <;> exact absurd w.inner.2.1 (show (1 : Fin 4) ≠ 2 by decide)
    · simp only [ctxAt, ppt, Prod.mk.injEq, ← part_plain nw] at w
      exact (so.2.2.1 l₂ m₂ (enc_pad so.1 w.2.2.2).1).elim
    · exact (no _ _ w).elim
    · exact absurd w.2 (label_off (v := "pad") (m := ["pair", "run", "source"]) (by decide) (by decide) (by decide))
    · exact (no _ _ w).elim
theorem shift_facts (hG : G.Ok) {s' μ} (i : Inv W z s) (c : CoreAt W z.fallen s (s, s', μ)) {y'} (pl : W.Places z s (.fall h P z.fallen links rounds) y')
    (o : FallOut s h s₁) {T} (m : T ∈ μ.support) :
    ShiftFacts s s' s₁ (Seals z.fallen s W.seals) (Seals (z.fallen ∪ P.toFinset) s W.seals)
      (s'.shifted (padsAtFall z.fallen links rounds (rowed T rounds (helds P z)))) := by
  have sub : z.fallen ⊆ z.fallen ∪ P.toFinset := subset_union_left
  have same : s'.pairs = s.pairs := congrArg (·.pairs) c.same
  refine ⟨shift_agrees hG i c pl m, ?_, ?_⟩
  · rintro _ _ ⟨l, ml, lf, j, mj, f, rfl, -⟩
    obtain ⟨-, lsub, y, hy, -, y2, y3, ⟨nw, -⟩, all⟩ := i.sealed l ml
    obtain ⟨mo, na, pe⟩ := all j (dmates_mono mj (lsub.trans sub))
    have jf := (mem_sdiff.1 (mem_erase.1 mj).2).2
    have pl' : Placed (z.fallen ∪ P.toFinset) y.2.2 j := ⟨na, jf, y2 ▸ lf⟩
    obtain ⟨cc, pc, nk⟩ := (i.seals l ml).2.2.2.2.1 (fun w => lf (sub w)) j (dmates_mono mj sub)
    rw [cpt_eq nw pc]
    refine ⟨fun w => ?_, ?_⟩
    · obtain ⟨p, mp, e⟩ := List.mem_map.1 w
      obtain ⟨y₁, hy₁, l₁, ml₁, e1, o₁, mo₁, pd₁, hit, c₁, f₁, n, u, k, pc₁, -, rfl⟩ := shift_of same i pl mp
      obtain ⟨rfl, a1, -⟩ := ctx_enc hG (i.seals l₁ ml₁).1 e
      obtain ⟨-, -, y₀, hy₀, f0, -, z3, -⟩ := i.sealed l₁ ml₁
      obtain rfl := (i.pairs.2 y₀ hy₀ y₁ hy₁).1 (f0.trans e1)
      have sid : y₀.2.2.sid = y.2.2.sid := z3.trans (((i.seals l ml).2.2.2.1 l₁ ml₁ a1).1.trans y3.symm)
      have out (a) (x : a ∈ P) : a ∈ z.fallen ∪ P.toFinset := mem_union_right _ (List.mem_toFinset.2 x)
      by_cases same' : (y.1, j) = (y₀.1, o₁)
      · obtain ⟨u1, rfl⟩ := Prod.mk.inj same'
        obtain rfl := (i.pairs.2 y hy y₀ hy₀).1 u1
        exact hit.elim (fun x => pl'.2.2 (out _ x)) fun x => pl'.2.1 (out _ x)
      have cd := ((i.pairs.2 y₀ hy₀ y hy).2 o₁ mo₁ j mo same').1
      split_ifs at cd with tw
      · obtain ⟨-, -, -, t1, t2⟩ := tw
        exact hit.elim (fun x => pl'.2.1 (out _ (t2 ▸ x))) fun x => pl'.2.2 (out _ (t1 ▸ x))
      · exact (cd (.inl pd₁)).2.elim (· (pc₁.trans (pe.trans pc).symm)) (· sid)
    · obtain ⟨-, -, -, -, -, sp, -⟩ := o
      rintro (w | w)
      · exact absurd w.1 (show (1 : Fin 4) ≠ 2 by decide)
      · exact (sp _ w.2).elim (fun x => nk (i.sub _ x)) fun x => ((pl.2.2.2.2 y hy).1 j mo pl').1 cc x (pe.trans pc)
  · rintro _ _ S no
    obtain ⟨-, ⟨-, b⟩ | ⟨f', w, v, -, b, -⟩⟩ := c.shift _ _ S
    · exact .inr b
    obtain ⟨l, ml, lf, j, mj, f, rfl, -⟩ := S
    obtain ⟨uq, lsub, y, hy, f0, y2, y3, ⟨nw, nw', -⟩, all⟩ := i.sealed l ml
    obtain ⟨mo, na, pe⟩ := all j (dmates_mono mj lsub)
    have jf := (mem_sdiff.1 (mem_erase.1 mj).2).2
    obtain ⟨cc, pc, -⟩ := (i.seals l ml).2.2.2.2.1 lf j mj
    obtain ⟨l', ml', lt⟩ := pl.2.2.1 y hy
    obtain ⟨b1, b2, -, -⟩ := Later.back (s := s) lt
    obtain ⟨-, hI, l3, l4, -, l6, -, -, -, -, -, -, lc⟩ := lt
    rw [f0, find_first ml uq] at lc
    have lc : l'.ctx = l.ctx := lc
    have hit : l'.party ∈ P ∨ j ∈ P := by
      by_contra n
      rw [not_or] at n
      refine no _ ⟨l, ml, ?_, j, mem_erase.2 ⟨(mem_erase.1 mj).1, mem_sdiff.2 ⟨(mem_sdiff.1 (mem_erase.1 mj).2).1, ?_⟩⟩, f, rfl, rfl⟩
      · simpa [lf] using y2 ▸ l4 ▸ n.1
      · simpa [jf] using n.2
    have ky : (rowed T rounds (helds P z)).map (·.1) = P := by rw [rowed, List.map_map]; exact helds_keys P z
    obtain ⟨A, mA⟩ : ∃ A, (j, A) ∈ (back l' y.2.1).rows y.2.1 z.fallen (rowed T rounds (helds P z)) := by
      have : ((((rowed T rounds (helds P z)).lookup l'.party).map fun x => (x.rows.lookup y.2.1).getD 0 j).or
          ((((rowed T rounds (helds P z)).lookup j).map fun x => (x.rows.lookup y.2.1).getD 0 l'.party).map .swap)).isSome := by
        rw [Option.isSome_or, Option.isSome_map, Option.isSome_map, Option.isSome_map, Bool.or_eq_true, lookup_some, lookup_some, ky]; exact hit
      obtain ⟨A, e⟩ := Option.isSome_iff_exists.1 this
      exact ⟨A, mem_rows.2 ⟨b1 ▸ mo, by rw [b2]; exact ⟨na, jf, y2 ▸ lf⟩, e⟩⟩
    have ne : l'.ctx ≠ [] := fun e => by have := (i.seals l ml).1; rw [← lc, e] at this; cases this
    obtain ⟨mx, -⟩ := (mem_flagged (links := links) (rounds := rounds)).2 ⟨l', ml', _, hI, ne, j, A, f, mA, rfl⟩
    have nw'' : y.2.1.1.receivers = ∅ := l3 ▸ nw'
    have at' : cpt s l j f l.ctx = (1, cc, label "pad", encode ([l'.ctx, y.2.1.1.part (min l'.party j), y.2.1.1.part (max l'.party j)] ++ [le 8 (modulus f)])) := by
      rw [cpt_eq nw pc, part_plain nw'', part_plain nw'', lc, l4, y2]; rfl
    refine .inl (List.mem_map.2 ⟨_, mem_shifted.2 ⟨_, mx, rfl, cc, _, w, 0, ?_, at' ▸ b.1, rfl⟩, at'.symm⟩)
    rw [same]; show s.pairs[l'.keys j]? = _; rw [l6]; exact pe.trans pc
theorem shift_same (hG : G.Ok) {s' μ} (i : Inv W z s) (c : CoreAt W z.fallen s (s, s', μ)) {y'} (pl : W.Places z s (.fall h P z.fallen links rounds) y')
    {T T'} (m : T ∈ μ.support) (m' : T' ∈ μ.support) :
    s'.shifted (padsAtFall z.fallen links rounds (rowed T rounds (helds P z))) = s'.shifted (padsAtFall z.fallen links rounds (rowed T' rounds (helds P z))) ∧
    roundTold s z.fallen rounds (rowed T rounds (helds P z)) = roundTold s z.fallen rounds (rowed T' rounds (helds P z)) := by
  refine ⟨keys_ext (shifted_keys (pads_shape z.fallen T T' (helds P z))) (shift_agrees hG i c pl m) (shift_agrees hG i c pl m'),
    keys_ext (stated_keys [] ?_) (round_agrees i c pl.1 m) (round_agrees i c pl.1 m')⟩
  simp only [List.map_flatMap]
  exact List.flatMap_congr fun l _ => round_shape l z.fallen T T' rounds (helds P z)
theorem goal_fall (hG : G.Ok) (h P F links rounds) : Goal k g (.fall h P F links rounds) := fun W z s s' μ lg i c Φ Φ' h0 hF => by
  by_cases fine : W.Places z s (.fall h P F links rounds) (⟨0, [], [], []⟩, []) ∧ W.Steps z (.fall h P F links rounds)
  swap; · exact rl_zero _ _ fun r => h0 r.1 r.2 fine
  obtain ⟨pl, st⟩ := fine
  obtain rfl : F = z.fallen := st.2.1
  have mays := mays_of st.2.2.1 st.2.2.2.1 st.2.2.2.2.1
  obtain ⟨T₀, m₀⟩ := μ.support_nonempty
  have ky (T) : (rowed T rounds (helds P z)).map (·.1) = P := by rw [rowed, List.map_map]; exact helds_keys P z
  have one {T} (m : T ∈ μ.support) : told s z.fallen links (rowed T rounds (helds P z)) = told s z.fallen links (rowed T₀ rounds (helds P z)) :=
    keys_ext (told_keys ((ky T).trans (ky T₀).symm)) (told_agrees i c pl st m) (told_agrees i c pl st m₀)
  let out := (helds P z).map fun y => (y.1, y.2.online, y.2.stored)
  have left : rl k g (Vault.answer false (.fall h P z.fallen links rounds)) (z, s, lg) Φ =
      avg (fixed (gc g) (s.fall h [] [])) fun r => Φ ((r.1, out), fell P z, r.2, lg) := by
    simp only [Vault.answer, rl_bind]
    erw [rl_falls mays, rl_map, rl_safely]
    rfl
  have right (T) : rr k g (.fall h P z.fallen links rounds) (Vault.answer true (.fall h P z.fallen links rounds)) (z, s', T) Φ' =
      avg (fixed (gc g) (s.fall h [] [])) fun r => Φ' ((r.1, out), fell P z,
        { r.2 with fixed := s'.shifted (padsAtFall z.fallen links rounds (rowed T rounds (helds P z))) ++ s'.fixed ++
          (told s z.fallen links (rowed T rounds (helds P z)) ++ roundTold s z.fallen rounds (rowed T rounds (helds P z))) ++
          r.2.fixed.drop s.fixed.length }, T) := by
    simp only [Vault.answer, rr_bind]
    erw [rr_falls mays, rr_map, rr_safely]
    have same : s' = { s with fixed := s'.fixed } := c.same
    have o : (rowed T rounds (helds P z)).map (fun y => (y.1, y.2.online, y.2.stored)) = out := by rw [rowed, List.map_map]; rfl
    simp only [HiddenStore.answer, o, if_true]
    rw [same, fall_fixed, fixed_map, avg_map]
    simp only [roundsOf, stated_append, told, roundTold, padsAtFall, ← same, List.append_assoc, o]
  rw [left, funext right]
  rw [avg_comm]
  refine avg_le_avg fun r m => ?_
  have o := leaves_fixed _ (fall_out s h) r m
  refine (hF (r.1, out) _ (r.2, _, μ) lg (inv_fall i pl o) (core_fall i c pl st o m₀ (shift_facts hG i c pl o m₀))).trans (avg_le_avg fun T m => ?_)
  rw [one m, (shift_same hG i c pl m m₀).1, (shift_same hG i c pl m m₀).2]
end MoulinHelped.Adaptive.OnBytes.Linking.Place
