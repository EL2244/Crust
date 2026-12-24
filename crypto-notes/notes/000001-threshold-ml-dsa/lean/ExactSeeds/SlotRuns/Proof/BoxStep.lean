import ExactSeeds.SlotRuns.Proof.BoxRun
import ExactSeeds.SlotRuns.Proof.BoxShift
import ExactSeeds.SlotRuns.Proof.BoxPacket
/-! Each call to the host of pads and covers fouls, shows a value with the drawn distribution, or is a test that rarely errs. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Box
open Classical Finset Function Common Engine
open SeedEngine (signed lagrange)
open SeedEngine.Proof.Cover (through degree_through through_point decode_eq decode_cover)
open SeedEngine.Proof.Pad (sum_signed)
open SeedEngine.Proof.Hidden (Shows)
open scoped ENNReal
variable {Γ : Profile} {G : Engine Γ} {C : Finset G.H} {L : BoxLog G} {w : G.Streams} {g : G.Dg} {j v : G.H} {f : Frame G} {d : Own G}
  {c : Rg}

theorem padSum_last {A : Type} [AddCommGroup A] {S : Finset G.H} (hj : j ∈ S \ C) (P : Sym2 G.H → A) :
    padSum C S j P = -∑ l ∈ (S \ C).erase j, padSum C S l P :=
  eq_neg_of_add_eq_zero_left ((add_sum_erase _ (fun j => padSum C S j P) hj).trans (sum_signed _ P))

/-- The log fixes the message that completes a place. -/
theorem last_at (k : Gives C L w) (same : ∀ l y, L.sent g l = some y → y.1 = f) {a x} (hj : j ∈ f.S a x \ C)
    (all : Others C (f.S a x) j (L.sent g)) :
    padSum C (f.S a x) j (fun p => w.pad f.r g p a x) = L.total C g (f.S a x) j fun y => y.1.t a x - y.2.1 a x := by
  rw [padSum_last hj, ← sum_neg_distrib]
  refine sum_congr rfl fun l hl => ?_
  obtain ⟨⟨f', d', m⟩, s⟩ := Option.ne_none_iff_exists'.1 (all l hl)
  obtain rfl : f' = f := same l _ s
  rw [s, ← k.1 _ _ _ _ _ s, send_eq]
  simp [(mem_sdiff.1 (mem_of_mem_erase hl)).1]

/-- The log fixes the last value toward v if the factors cancel. -/
theorem last_to (k : Gives C L w) (same : ∀ l y, L.sent g l = some y → y.1 = f) (hj : j ∈ f.O \ C) (all : Others C f.O j (L.sent g))
    (r : f.rings c) (h : L.Cancels C g j f d c) (hv : ∀ l ∈ (f.O \ C).erase j, v ∈ f.O.erase l) :
    hiddenTo C w g j f d v c = L.total C g f.O j fun y => y.1.b v c - y.2.2.1 v c := by
  have zero : G.cut c (∑ i, w.blind f.lab.1 G.plus f.lab.2 v c i * d.κ c i) =
      -∑ l ∈ (f.O \ C).erase j, blindOf L g c (w.blind f.lab.1 G.plus f.lab.2 v c) l := by
    have (l : G.H) : blindOf L g c (w.blind f.lab.1 G.plus f.lab.2 v c) l =
        G.cut c (∑ i, w.blind f.lab.1 G.plus f.lab.2 v c i * ((L.sent g l).map fun y => y.2.1.κ c i).getD 0) := by
      unfold blindOf
      cases L.sent g l <;> simp
    simp only [this]
    rw [← map_sum, ← map_neg, sum_comm, ← sum_neg_distrib]
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    rw [← mul_sum, ← mul_neg, eq_neg_of_add_eq_zero_left (h i)]
    rfl
  rw [hiddenTo, zero, padSum_last hj, ← neg_add, ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun l hl => ?_
  obtain ⟨⟨f', d', m⟩, s⟩ := Option.ne_none_iff_exists'.1 (all l hl)
  obtain rfl : f' = f := same l _ s
  rw [blindOf, s, ← k.1 _ _ _ _ _ s, send_eq]
  simp only [Option.map_some, Option.getD_some, if_pos (And.intro (hv l hl) r), hiddenTo]
  abel

/-- The log fixes the point for a bundle once n_h - κ honest parties have sent. -/
theorem last_point (k : Gives C L w) (same : ∀ l y, L.sent g l = some y → y.1 = f) (sp : G.Spare) (hj : j ∈ f.O) {n} (b : f.B c n)
    (many : ¬ #(L.earlier C g f.O) + G.kappa < #(f.O \ C)) : hiddenCover C c f.O (w.cover f.r g · c n) j =
      lagrange (Sum.elim (G.slots c).a (G.pts c).x) (univ.disjSum (f.O ∩ C ∪ L.earlier C g f.O))
        (Sum.elim 0 fun l => if l ∈ C then 0 else ((L.sent g l).map fun y => y.2.2.2.2 c n - y.2.1.p c n).getD 0) ((G.pts c).x j) := by
  rw [lagrange_online (G.slots c) (E := L.earlier C g f.O) (filter_subset _ _) many
    (degree_through (G.pts c) f.O (hiddenCover C c f.O (w.cover f.r g · c n))) (fun s => ?_) fun l hl => ?_, through_point _ _ hj]
  · exact (decode_eq ..).symm.trans (congrFun (decode_cover (G.slots c) (hidden_card sp f.O) _) s)
  rcases mem_union.1 hl with a | a
  · rw [through_point _ _ (mem_inter.1 a).1, if_pos (mem_inter.1 a).2]
    refine sum_eq_zero fun K hK => ?_
    simp only [mem_filter] at hK
    exact absurd (mem_inter.1 a).2 (disjoint_left.1 hK.1.2.2 hK.2)
  · obtain ⟨o, s⟩ := mem_filter.1 a
    obtain ⟨⟨f', d', m⟩, s⟩ := Option.ne_none_iff_exists'.1 s
    obtain rfl : f' = f := same l _ s
    rw [through_point _ _ (mem_sdiff.1 o).1, if_neg (mem_sdiff.1 o).2, s, ← k.1 _ _ _ _ _ s, send_eq]
    simp only [Option.map_some, Option.getD_some, if_pos (And.intro (mem_sdiff.1 o).1 b), add_sub_cancel_left]

/-- The log has no foul and is neat. -/
def Good (C : Finset G.H) (L : BoxLog G) : Prop := ¬ L.foul ∧ Neat C L
/-- The kinds of calls, for this host. -/
abbrev Kinds (C : Finset G.H) := Kind (unif G.Streams) (boxReal C) (boxIdeal C) (Gives C) BoxLog.foul (Good C)

theorem update_some {β : Type} {T : G.Dg → G.H → Option β} (n : T g j = none) (y : β) {g' l z} :
    update T g (update (T g) j (some y)) g' l = some z ↔ T g' l = some z ∨ (g' = g ∧ l = j ∧ z = y) := by
  by_cases a : g' = g
  · subst a
    by_cases b : l = j
    · subst b; simp [n, eq_comm]
    · simp [b]
  · simp [a]

theorem send_shows (few : #C ≤ Γ.f) (onto : ∀ c, Surjective (G.cut c)) (neat : Neat C L) (fair : ¬ L.Fouls C (.send g j f d)) :
    Shows (unif G.Streams) (Gives C L) (fun w => boxReal C w (.send g j f d))
      ((unif G.Sent).map fun u => L.message C g j f d u.1 u.2.1 u.2.2) := by
  simp only [BoxLog.Fouls, not_or, not_not] at fair
  obtain ⟨n, hj, same, spare, packs⟩ := fair
  replace packs : ∀ c n, f.B c n → G.Spare ∧ #f.O = Γ.M := fun c n b => not_not.1 fun e => packs ⟨⟨c, n, b⟩, e⟩
  replace same : ∀ l y, L.sent g l = some y → y.1 = f := fun l y s => not_not.1 fun e => same ⟨l, y, s, e⟩
  have honest := (mem_sdiff.1 hj).2
  refine shows_congr (shows_read (φ := fun w => boxReal C w (.send g j f d))
    (fun u : G.Sent => L.message C g j f d u.1 u.2.1 u.2.2) fun δ => ?_) fun w k => ?_
  · obtain ⟨e, null, p, q, t⟩ := joint neat (j := j) (d := d) same δ
    refine ⟨e, null.keeps, fun w => ?_⟩
    simp only [send_eq, BoxLog.message]
    refine Prod.ext (funext₂ fun a x => if_ctx_congr .rfl (fun s => if_ctx_congr .rfl (fun _ => rfl) fun o => ?_) fun _ => rfl)
      (Prod.ext (funext₂ fun v c => if_ctx_congr .rfl (fun s => if_ctx_congr .rfl (fun _ => rfl) fun o => ?_) fun _ => rfl)
        (funext₂ fun c b => if_ctx_congr .rfl (fun s => if_ctx_congr .rfl (fun o => ?_) fun _ => rfl) fun _ => rfl))
    · simp only [Prod.fst_add, Pi.add_apply, if_pos s, add_pad, padSum_add, p a x (freeAt n (mem_sdiff.2 ⟨s, honest⟩) o), add_assoc]
    · simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, if_pos s, hiddenTo_add, add_assoc]
      rw [q v c]
      by_cases all : Others C f.O j (L.sent g)
      · by_cases hv : v ∈ C
        · refine freeTo_blind neat (onto c) same (.inl n) hj (fun h => o ⟨hv, all, h⟩) fun g' l y ne s' lab r _ => ?_
          by_contra no
          exact spare ⟨all, ⟨c, s.2⟩, g', l, y, ne, s', lab, ⟨c, r⟩, fun b hb nb => no ⟨b, hb, .inl nb⟩⟩
        · exact freeTo_pad neat same (.inl n) hj (mem_erase.2 ⟨(mem_erase.1 s.1).1, mem_sdiff.2 ⟨mem_of_mem_erase s.1, hv⟩⟩) (.inr rfl)
      · obtain ⟨b, hb, nb⟩ : ∃ b ∈ (f.O \ C).erase j, L.sent g b = none := by
          simpa only [Others, not_forall, not_not, exists_prop] using all
        exact freeTo_pad neat same (.inl n) hj hb (.inl nb)
    · simp only [Prod.snd_add, Pi.add_apply, if_pos s, add_cover, hiddenCover_add, add_assoc,
        t c b (freePoint few (packs c b s.2).1 (packs c b s.2).2 n hj o)]
  · simp only [send_eq, BoxLog.message]
    refine Prod.ext (funext₂ fun a x => if_ctx_congr .rfl (fun s => ?_) fun _ => rfl)
      (Prod.ext (funext₂ fun v c => if_ctx_congr .rfl (fun s => ?_) fun _ => rfl)
        (funext₂ fun c b => if_ctx_congr .rfl (fun s => ?_) fun _ => rfl))
    · split_ifs with o
      exacts [by rw [last_at k same (mem_sdiff.2 ⟨s, honest⟩) o], rfl]
    · split_ifs with o
      · rw [last_to k same hj o.2.1 s.2 o.2.2 fun l hl => mem_erase.2 ⟨?_, mem_of_mem_erase s.1⟩]
        rintro rfl
        exact (mem_sdiff.1 (mem_of_mem_erase hl)).2 o.1
      · rfl
    · split_ifs with o
      exacts [rfl, by rw [last_point k same (packs c b s.2).1 s.1 s.2 o]]

theorem send_kind (few : #C ≤ Γ.f) (onto : ∀ c, Surjective (G.cut c)) (h : Good C L) (ε) : Kinds C (.send g j f d) L ε := by
  by_cases fair : L.Fouls C (.send g j f d)
  · refine .fouls fun r hr => ?_
    simp only [boxIdeal, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
    obtain ⟨u, -, u', -, u'', -, rfl⟩ := hr
    exact .inr fair
  have n : L.sent g j = none := not_not.1 fun e => fair (.inl e)
  refine .shows (fun m => { L with
    sent := update L.sent g (update (L.sent g) j (some (f, d, m))), foul := L.foul ∨ L.Fouls C (.send g j f d) }) ?_ (fun m w => ?_)
    fun m => ⟨fun e => e.elim h.1 fair, ?_⟩
  · have := (send_shows few onto h.2 fair).map fun m => (m, ({ L with
      sent := update L.sent g (update (L.sent g) j (some (f, d, m))), foul := L.foul ∨ L.Fouls C (.send g j f d) } : BoxLog G))
    convert this using 1
    rw [unif_prod, unif_prod]
    simp only [PMF.map_comp, PMF.map_bind]
    rfl
  · simp only [Gives, update_some n]
    constructor
    · exact fun k => ⟨⟨fun _ _ _ _ _ s => k.1 _ _ _ _ _ (.inl s), k.2⟩, k.1 _ _ _ _ _ (.inr ⟨rfl, rfl, rfl⟩)⟩
    · rintro ⟨k, e⟩
      refine ⟨?_, k.2⟩
      rintro g' l f' d' m' (s | ⟨rfl, rfl, s⟩)
      · exact k.1 _ _ _ _ _ s
      · cases s; exact e
  · have same : ∀ l y, L.sent g l = some y → y.1 = f := fun l y s => not_not.1 fun e => fair (.inr (.inr (.inl ⟨l, y, s, e⟩)))
    simp only [Neat, update_some n]
    rintro g' l f' d' m' (s | ⟨rfl, rfl, s⟩)
    · refine ⟨(h.2 _ _ _ _ _ s).1, ?_⟩
      rintro l' y (s' | ⟨rfl, rfl, rfl⟩)
      exacts [(h.2 _ _ _ _ _ s).2 _ _ s', (same _ _ s).symm]
    · cases s
      refine ⟨not_not.1 fun e => fair (.inr (.inl e)), ?_⟩
      rintro l' y (s' | ⟨-, rfl, rfl⟩)
      exacts [same _ _ s', rfl]
end ExactSeeds.SlotRuns.Proof.Box
