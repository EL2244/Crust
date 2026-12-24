import Rime.Mldsa87.Proof.Stamped.InvDeed
import Rime.Mldsa87.Proof.Stamped.InvFacts
import Rime.Mldsa87.Proof.Stamped.InvTidy
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Share
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n} {g : Table ρ W} {act named : Bool} {G : Group (Gs ρ W)} {s s' : State ρ W} {b b' : Book ρ W}
theorem hashAt_congr {y} (h : b.over y = b'.over y) : hashAt g act named b y = hashAt g act named b' y := by rw [hashAt_eq, hashAt_eq, h]
theorem valueAt_congr (h : b.plans = b'.plans) (z) : valueAt g act named b z = valueAt g act named b' z := by
  cases z <;> simp only [valueAt, h]
  exact congrArg (B.take 64) (hashAt_congr (by rw [Book.over, Book.over, h]))
theorem picksOf_congr {c e} (h : b.under e.D = b'.under e.D) : picksOf g act G b c e = picksOf g act G b' c e := by
  unfold picksOf digitsOf; simp only [readAt_digits, readAt_offset, entryOf, h]
theorem Source.mono {K K' : Kept ρ W} {j d p} (h : Source g G K j d p) (o : K.opened ⊆ K'.opened) (l : K.log ⊆ K'.log) :
    Source g G K' j d p := h.imp (fun ⟨a, c, m, r⟩ => ⟨a, c, o m, r⟩) fun ⟨sd, m, r⟩ => ⟨sd, l m, r⟩
theorem Sound.grow (so : Sound g act named G s) {T K₁ more} (t : Told g act named T s.kept K₁)
    (hk : s'.kept = { K₁ with signed := more ++ K₁.signed }) (hT : ∀ z, T z → Mild z ∨ ∃ x ∈ s'.kept.signed, Heard G.pk x.2.2.2 z)
    (hm : ∀ i a c e, (i, a, c, e) ∈ more → (∀ j ∈ a.S.1, Source g G s'.kept j (c.cms j) (e.pads j)) ∧
      ((∃ P ∈ s'.kept.book.plans, P.point G.gid s'.kept.book.pads = some (stampOf G a c e) ∧ P.D = e.D) ∨
        (Low.s (stampOf G a c e), e.D) ∈ s'.kept.log ∧
          ∀ P ∈ s'.kept.book.plans, P.point G.gid s'.kept.book.pads ≠ some (stampOf G a c e)) ∧
      ∃ tr : Dig, (Low.f G.pk.encode, tr) ∈ s'.kept.log ∧ (Low.f (tr.bytes ++ e.msg), e.mu) ∈ s'.kept.log)
    (hn : ∀ i ct pts, (i, .answer ct pts) ∈ s'.base.log → (i, .answer ct pts) ∈ s.base.log) : Sound g act named G s' := by
  obtain ⟨kb, -, -, ko, ks⟩ := t.lasts.fields
  have b : s'.kept.book = s.kept.book := hk ▸ kb
  have o : s'.kept.opened = s.kept.opened := hk ▸ ko
  have sg : s'.kept.signed = more ++ s.kept.signed := hk ▸ congrArg _ ks
  have up : s.kept.log ⊆ s'.kept.log := fun _ m => hk ▸ t.lasts.mem m
  have new {x} (m : x ∈ s'.kept.log) := t.new (show x ∈ K₁.log from by rwa [hk] at m)
  have sub : s.kept.signed ⊆ s'.kept.signed := sg ▸ List.subset_append_right ..
  refine ⟨fun e m => b ▸ (new m).elim (so.true e) (·.1), b ▸ o ▸ so.led, b ▸ so.slot, fun i a c e x => ?_, fun y d m => ?_,
    fun D mu d m => ?_, fun i ct pts m => ?_⟩
  · rcases List.mem_append.1 (sg ▸ x) with x | x
    · exact hm i a c e x
    · obtain ⟨a1, a2, tr, a3, a4⟩ := so.signed i a c e x
      exact ⟨fun j hj => (a1 j hj).mono (o ▸ List.Subset.refl _) up, b ▸ a2.imp_right fun q => ⟨up q.1, q.2⟩, tr, up a3, up a4⟩
  · rcases new m with m | ⟨-, q⟩
    · exact (so.asked y d m).imp_right (.imp_right fun ⟨x, hx, r⟩ => ⟨x, sub hx, r⟩)
    · rcases hT _ q with q | ⟨x, hx, q | q | ⟨_, ⟨⟩, q⟩⟩
      exacts [q.elim, q.elim, (nomatch q), q.imp_right (.imp_right fun r => ⟨x, hx, r⟩)]
  · rcases new m with m | ⟨-, q⟩
    · exact let ⟨x, hx, r⟩ := so.read D mu d m; ⟨x, sub hx, r⟩
    · rcases hT _ q with q | ⟨x, hx, q | q | ⟨_, q, -⟩⟩
      exacts [q.elim, q.elim, ⟨x, hx, (Stamped.Point.session.inj (Low.s.inj q)).1.symm⟩, (nomatch q)]
  · obtain ⟨a, c, e, x, r⟩ := so.give i ct pts (hn i ct pts m)
    exact ⟨a, c, e, sub x, b ▸ r⟩
theorem Sound.told (so : Sound g act named G s) {T} (t : Told g act named T s.kept s'.kept)
    (hT : ∀ z, T z → Mild z ∨ ∃ x ∈ s'.kept.signed, Heard G.pk x.2.2.2 z)
    (hn : ∀ i ct pts, (i, .answer ct pts) ∈ s'.base.log → (i, .answer ct pts) ∈ s.base.log) : Sound g act named G s' :=
  so.grow (more := []) t rfl hT nofun hn
theorem Sound.made (so : Sound g act named G s) (i n) : Sound g act named G { s with kept := s.kept.made i n (g (.tok n)) } :=
  ⟨fun e m => (List.mem_cons.1 m).elim (fun q => q ▸ rfl) fun m => (so.true e m).trans (valueAt_congr rfl _), so.led, so.slot,
    fun i a c e x => let ⟨a1, a2, tr, a3, a4⟩ := so.signed i a c e x
      ⟨fun j hj => (a1 j hj).mono (List.Subset.refl _) (List.subset_cons_self ..), a2.imp_right fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩,
        tr, List.mem_cons_of_mem _ a3, List.mem_cons_of_mem _ a4⟩,
    fun y d m => so.asked y d ((List.mem_cons.1 m).resolve_left nofun),
    fun D mu d m => so.read D mu d ((List.mem_cons.1 m).resolve_left nofun),
    fun i ct pts m => let ⟨a, c, e, x, r⟩ := so.give i ct pts m; ⟨a, c, e, x, r⟩⟩
theorem slots_at (b : Book ρ W) (gid i a cms) : Slots b i a cms (slotsAt g b gid i a cms) :=
  Lv.fixed (t := g) (slots_leaves call b gid i a cms) _ (by
    rw [fixed_eval g (noDraw_slots noDraw_call _ _ _ _ _), eval_slots]; exact (PMF.mem_support_pure_iff _ _).2 rfl)
theorem plan_fresh (l : Live g act named s) (hG : G ∈ s.base.group) {P : Plan ρ W} (n : P.n ∉ s.kept.book.plans.map (·.n))
    (tr : P.tr = B.take 64 (hashAt g act named s.kept.book G.pk.encode)) (gd : (s.kept.planned G P).Good) :
    (∀ x ∈ s.kept.signed, P.D ≠ x.2.2.2.D) ∧ (s.kept.planned G P).book.over G.pk.encode = s.kept.book.over G.pk.encode ∧
    ∀ e ∈ s.kept.log, valueAt g act named (s.kept.planned G P).book e.1 = valueAt g act named s.kept.book e.1 := by
  have up {e} (m : e ∈ s.kept.log) : e ∈ (s.kept.planned G P).log := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)
  have so := l.sound G hG
  have ne : ∀ x ∈ s.kept.signed, P.D ≠ x.2.2.2.D := fun ⟨i, a, c, e⟩ x q => by
    rcases (so.signed _ _ _ _ x).2.1 with ⟨P', m, -, d⟩ | ⟨m, -⟩
    · have := gd.1 _ (List.mem_cons_self ..) _ (up ((l.und hG).plans P' m).1) (q.trans d.symm)
      exact n (List.mem_map.2 ⟨P', m, (Low.dig.inj this).symm⟩)
    · cases gd.1 _ (List.mem_cons_self ..) _ (up m) q
  have skip {y : Bytes} (h : y.take 64 = P.tr.bytes → (y.drop 66).take 64 ≠ P.D.bytes) :
      (s.kept.planned G P).book.over y = s.kept.book.over y :=
    List.find?_cons_of_neg fun q => h (of_decide_eq_true q).1 (of_decide_eq_true q).2.1
  have pk := skip (y := G.pk.encode) fun q => (gd.2.1 _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) q).elim
  refine ⟨ne, pk, fun ⟨z, d⟩ m => ?_⟩
  cases z with
  | s x =>
    cases x with
    | session D mu =>
      obtain ⟨x, hx, rfl⟩ := so.read D mu d m
      simp only [valueAt, readAt_ct, entryOf, Book.under, Kept.planned, List.find?_cons_of_neg (p := fun P : Plan ρ W => decide (P.D = _))
        fun q => ne x hx (of_decide_eq_true q)]
    | commit => simp only [valueAt, readAt_cm, Book.empty]
    | stamp => simp only [valueAt, readAt_stamp, Book.empty]
    | _ => rfl
  | f y =>
    refine congrArg (B.take 64) (hashAt_congr ?_)
    rcases so.asked y d m with rfl | h | ⟨⟨i, a, c, e⟩, x, ⟨t, rfl⟩ | ⟨w, rfl⟩⟩
    · exact pk
    · rw [over_short _ (by omega), over_short _ (by omega)]
    · exact skip fun _ q => ne _ x (bytes_injective (q.symm.trans (Stamped.place ((l.und hG).signed _ _ _ _ x).2.2 t).1))
    · refine skip fun q _ => ?_
      obtain ⟨-, -, t, m', -⟩ := so.signed _ _ _ _ x
      exact so.mu_ne l.good x m' ((bytes_injective ((take_bytes_append ..).symm.trans q)).trans (tr.trans (so.true _ m').symm))
  | _ => rfl
theorem Sound.bind (l : Live g act named s) (hG : G ∈ s.base.group) {i k a c K₀} {t : Tok ρ W}
    (e₀ : K₀ = if s.kept.book.Opens i a then s.kept.planned G (planAt g act named G i a c s.kept.book) else s.kept)
    (x : (s.links (i, k)).other = some (a, none)) (tn : t.n = a.n) (tS : t.S = a.S) (hk : s'.kept = K₀.shows G.gid i t c)
    (hb : s'.base.log = s.base.log) (u' : Under G s') (gd : s'.kept.Good) : Sound g act named G s' := by
  have u := l.und hG
  have so := l.sound G hG
  obtain ⟨t1, t2, -, -, t5, -⟩ := u.link i k a none x
  have p : Planned G i a c s.kept K₀ := by
    rw [e₀]; split_ifs with o
    exacts [.inr ⟨o, _, _, _, slots_at .., rfl⟩, .inl rfl]
  obtain ⟨-, -, f3, f4, -, -, f7, f8, f9, -, f11⟩ := p.fields
  have np : s.kept.book.pads t.n = none := by
    rw [← Option.not_isSome_iff_eq_none, tn]; exact fun q => t5 rfl (u.pads _ q)
  have pl : s'.kept.book.plans = K₀.book.plans := hk ▸ rfl
  have mk : s'.kept.book.made = s.kept.book.made := hk ▸ f3
  have op : s'.kept.opened = (i, t, c) :: s.kept.opened := hk ▸ congrArg _ f7
  have pd : s'.kept.book.pads = update s.kept.book.pads t.n (some t.pad) := hk ▸ congrArg (update · _ _) f4
  have sg : s'.kept.signed = s.kept.signed := hk ▸ f8
  have lg : s'.kept.log = K₀.log := hk ▸ rfl
  have key : (∀ e ∈ K₀.log, e.2 = valueAt g act named K₀.book e.1 ∧ (e ∈ s.kept.log ∨ e.1 = .f G.pk.encode ∨ e.1 = .dig a.n)) ∧
      (∀ x ∈ s.kept.signed, K₀.book.under x.2.2.2.D = s.kept.book.under x.2.2.2.D) ∧
      (Box.Leads i a.S → a.n ∈ K₀.book.plans.map (·.n)) ∧
      ∀ P ∈ K₀.book.plans, P ∈ s.kept.book.plans ∨ P = planAt g act named G i a c s.kept.book := by
    by_cases o : s.kept.book.Opens i a
    · rw [if_pos o] at e₀; subst e₀
      obtain ⟨k1, k2, k3⟩ := plan_fresh l hG (P := planAt g act named G i a c s.kept.book) o.2 rfl (gd.of (lg ▸ List.Subset.refl _)
        fun q => by rwa [hk] at q)
      refine ⟨fun e m => ?_, fun x hx => List.find?_cons_of_neg fun q => k1 x hx (of_decide_eq_true q),
        fun _ => List.mem_cons_self .., fun P m => (List.mem_cons.1 m).symm⟩
      rcases List.mem_cons.1 m with rfl | m
      · exact ⟨rfl, .inr (.inr rfl)⟩
      rcases List.mem_cons.1 m with rfl | m
      · exact ⟨congrArg (B.take 64) (hashAt_congr k2.symm), .inr (.inl rfl)⟩
      · exact ⟨(so.true e m).trans (k3 e m).symm, .inl m⟩
    · rw [if_neg o] at e₀; subst e₀
      exact ⟨fun e m => ⟨so.true e m, .inl m⟩, fun _ _ => rfl, fun h => by_contra fun q => o ⟨h, q⟩, fun _ => .inl⟩
  obtain ⟨k1, k2, k3, k4⟩ := key
  refine ⟨fun e m => (k1 e (lg ▸ m)).1.trans (valueAt_congr pl.symm _), fun j a' c' m h => ?_, fun P m j hj d q => ?_,
    fun j a' c' e y => ?_, fun y d m => ?_, fun D mu d m => ?_, fun j ct pts m => ?_⟩
  · rw [pl]
    rcases List.mem_cons.1 (op ▸ m) with q | m
    · obtain ⟨rfl, rfl, rfl⟩ : j = i ∧ a' = t ∧ c' = c := by simpa using q
      exact tn ▸ k3 (tS ▸ h)
    · exact List.map_subset _ f11 (so.led j a' c' m h)
  · rcases k4 P (pl ▸ m) with m | rfl
    · exact so.slot P m j hj d q
    · simp only [planAt, slotsAt] at q hj ⊢
      rw [if_pos hj] at q
      split_ifs at q
      cases f : s.kept.book.find j (c.cms j) <;> rw [f] at q <;> cases q; rfl
  · obtain ⟨a1, a2, tr, a3, a4⟩ := so.signed j a' c' e (sg ▸ y)
    refine ⟨fun j hj => (a1 j hj).mono (op ▸ List.subset_cons_self ..) (lg ▸ f9), ?_, tr, lg ▸ f9 a3, lg ▸ f9 a4⟩
    refine a2.imp (fun ⟨P, m, q, d⟩ => ⟨P, pl ▸ f11 m, pd ▸ point_update q np, d⟩) fun ⟨m, no⟩ => ⟨lg ▸ f9 m, fun P hP q => ?_⟩
    by_cases w : ∃ j ∈ P.S.1, P.slot j = .inl t.n
    · obtain ⟨j', hj, w⟩ := w
      obtain ⟨-, -, _, _, -, -, -, -, -, r⟩ := u'.plans P hP
      obtain ⟨rfl, cm⟩ := u.seat (mk ▸ (r j' hj).1 _ w) (tn ▸ t1)
      obtain ⟨b1, -, b3⟩ := point_stampOf q
      rcases a1 j' (b1 ▸ hj) with ⟨a'', c'', o, q', -⟩ | ⟨sd, m', -⟩
      · have := (u.opened _ _ _ o).1
        rw [q', (b3 j' (b1 ▸ hj)).1, cm] at this
        exact t5 rfl (List.mem_map.2 ⟨_, o, (l.token hG this t1).1⟩)
      · cases l.good.1 _ (u.made _ _ _ t1).2.2 _ m' (cm.symm.trans (b3 j' (b1 ▸ hj)).1.symm)
    · have q' : P.point G.gid s.kept.book.pads = some (stampOf G a' c' e) := by
        rw [pd] at q
        refine (point_congr fun j hj n z => ?_).trans q
        exact (update_of_ne (fun r : n = t.n => w ⟨j, hj, r ▸ z⟩) ..).symm
      rcases k4 P (pl ▸ hP) with m | rfl
      exacts [no P m q', w ⟨i, t2, tn ▸ (slots_at ..).1⟩]
  · rcases (k1 _ (lg ▸ m)).2 with m | q | q
    exacts [sg ▸ so.asked y d m, .inl (Low.f.inj q), (nomatch q)]
  · rcases (k1 _ (lg ▸ m)).2 with m | q | q
    exacts [sg ▸ so.read D mu d m, (nomatch q), (nomatch q)]
  · obtain ⟨a', c', e, y, r, z⟩ := so.give j ct pts (hb ▸ m)
    have : s'.kept.book.under e.D = s.kept.book.under e.D := (show _ = K₀.book.under e.D by rw [Book.under, pl]; rfl).trans (k2 _ y)
    exact ⟨a', c', e, sg ▸ y, r, by rwa [picksOf_congr this]⟩
end Rime.Mldsa87.Share
