import Moulin.Proof.Majority.Roster.LoneChainBase
import Moulin.Proof.Majority.Roster.LoneKey
import MoulinUnaided.Proof.Shared.RareWorld
open Moulin.Engine MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Fourth.Close
open Classical Finset
open MoulinUnaided.Whole.LatticeCommit (ComKey ComKeys Bits piece Notes)
open Moulin.Engine.Maj.Com (lookup_map)
open MoulinUnaided.Whole.SeedLayer (place)
open MoulinUnaided.Whole.KeyStore (Store Covered place_inj)
open MoulinUnaided.Whole.KeyStore.Chain (look_cons)
open MoulinUnaided.Whole.CrsLayer.Chain (seenOf Tame Level Began Head seen_some head_seen)
variable {G : Setup} {D : Finset (Fin 256)}

def Full (l : Opened G) (d : Digest G) : Prop := ∀ i ∈ d.1.new \ G.C, (l.lookup (i, .four, d)).isSome
theorem under_four (d : Digest G) : d.under .four = d.near := if_pos rfl
theorem Full.cons {l : Opened G} {d} (h : Full l d) (y) : Full (y :: l) d := fun i hi => by
  rw [show y = (y.1, y.2) from rfl, look_cons]
  split_ifs
  exacts [rfl, h i hi]
theorem passes_sent {u : Notes G} {K j d r} (hp : u.Passes K j .four d r) {i} (hi : i ∈ d.1.new \ G.C) :
    u.sent.lookup (i, .four, d.near) = some (r.aux i) := by
  obtain ⟨d', e, q⟩ := hp.1 i hi
  rwa [under_four, Digest.near_of_held e] at q
theorem passes_full {u : Notes G} {K j d r} (hp : u.Passes K j .four d r) : Full u.opened d.near := fun i hi => by
  rw [Notes.opened, lookup_map, passes_sent hp (d.near_fst ▸ hi)]; rfl
variable (F : Face G) (name : Digest G → Piece) (ρ : Rules G) (k : Supply D G) (π : Trapdoor (naming D G).N) (x : Fin 256)
  (bad : ℕ → Points G → Set Coin)
def Keys : Prop := ∀ b (i : Party G), i ∈ G.C → place b i ≠ x → ∀ u a l,
  LatticeCommit.Opens (keysOf k (.inl b) i) u a l → a = LatticeCommit.read ((k.1.ring (.inl b)).2 i) u
abbrev Sets (G : Setup) := List (Digest G × Point G × Val G)
def Ringed (u : Book G (Slot G)) (w : World G) : Prop := ∀ c j t, Head w c j t → ∀ r ∈ t.to, Covered (G := G) D (half t) r ∧
  (∃ q, u.rings.lookup c = some q ∧ q.four = keysOf k (.inl (half t))) ∧ (u.drawn.lookup c).isSome
structure Live (u : Book G (Slot G)) (w : World G) (n : ℕ) (S : Coins G) (sets : Sets G) : Prop where
  reach : Reached F ρ k π w
  clean : ∀ d g, w.fours.lookup d = some g → Full u.notes.opened d
  sent : ∀ i d, (u.notes.opened.lookup (i, .four, d)).isSome → (w.nearTag .four d i).isSome
  count : n = sets.length ∧ (sets.map (·.1)).Nodup
  set : ∀ y ∈ sets, (w.Ripe y.1 ∧ y.1.near = y.1) ∧ Full u.notes.opened y.1 ∧ S y.2.1 = some y.2.2 ∧
    y.2.1 = spotOf name k u.notes.opened y.1 ∧ (∃ j ∈ y.1.1.new \ G.C, place (half y.1.1) j = x) ∧
    (∀ r ∈ y.1.1.to, y.2.2.2 ∉ bad r (w.points ρ (strs k y.1.1) y.1)) ∧ ∀ g, w.fours.lookup y.1 = some g → g = y.2.2.2
  only : ∀ p v, S p = some v → p ∈ sets.map (·.2.1)
  closed : ∀ d, Full u.notes.opened d → u.closer d = some x → d ∈ sets.map (·.1)
  rings : Ringed k u w
variable {F name ρ k π x bad} {u u' : Book G (Slot G)} {w w' : World G} {n : ℕ} {S : Coins G} {sets : Sets G}
  {c : ℕ} {j : Party G} {d : Digest G} {t : Moulin.Engine.Task G}

theorem live_empty (hρ : ρ.Ok) : Live F name ρ k π x bad .empty .empty 0 (fun _ => none) [] :=
  ⟨.empty hρ, fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), ⟨rfl, List.nodup_nil⟩, fun _ h => (nomatch h),
    fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ _ ⟨_, h, _⟩ => nomatch h⟩
theorem Live.book (h : Live F name ρ k π x bad u w n S sets) (e1 : u'.notes.sent = u.notes.sent) (e2 : u'.rings = u.rings)
    (e3 : u'.drawn = u.drawn) : Live F name ρ k π x bad u' w n S sets := by
  have e : u'.notes.opened = u.notes.opened := by rw [Notes.opened, Notes.opened, e1]
  refine ⟨h.reach, e ▸ h.clean, e ▸ h.sent, h.count, e ▸ h.set, h.only, fun d a b => ?_, ?_⟩
  · exact h.closed d (e ▸ a) (by rwa [Book.closer, e1] at b)
  · unfold Ringed; rw [e2, e3]; exact h.rings
theorem Live.grown (h : Live F name ρ k π x bad u w n S sets) (m : Goes F ρ k π w w')
    (e : ∀ d g, w'.fours.lookup d = some g → w.fours.lookup d = some g ∨
      Full u.notes.opened d ∧ ∀ y ∈ sets, y.1 = d → g = y.2.2.2) (e1 : u'.notes.sent = u.notes.sent) (r : Ringed k u' w') :
    Live F name ρ k π x bad u' w' n S sets := by
  have e' : u'.notes.opened = u.notes.opened := by rw [Notes.opened, Notes.opened, e1]
  refine ⟨m.reached h.reach, fun d g q => e' ▸ (e d g q).elim (h.clean d g) (·.1), fun i d q => m.nearTag (h.sent i d (e' ▸ q)),
    h.count, fun y hy => ?_, h.only, fun d a b => h.closed d (e' ▸ a) (by rwa [Book.closer, e1] at b), r⟩
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := h.set y hy
  refine ⟨⟨m.ripe s0.1, s0.2⟩, e' ▸ s1, s2, e' ▸ s3, s4, fun r hr => ?_, fun g q => (e _ g q).elim (s6 g) fun a => a.2 y hy rfl⟩
  rw [m.points h.reach.tame s0.1]
  exact s5 r hr
theorem Ringed.level (h : Ringed k u w) (l : Level w w') : Ringed k u w' := fun c j t q => h c j t ((l.head ..).1 q)
theorem Ringed.began (h : Ringed k u w) (b : Began w w' j t) {q y} (e2 : u'.rings = (w.runs.length, q) :: u.rings)
    (e3 : u'.drawn = (w.runs.length, y) :: u.drawn) (hq : q.four = keysOf k (.inl (half t)))
    (hc : ∀ r ∈ t.to, Covered (G := G) D (half t) r) : Ringed k u' w' := fun c j' t' s r hr => by
  rw [e2, e3, look_cons, look_cons]
  rcases (b.head ..).1 s with s | ⟨rfl, rfl, rfl⟩
  · simp only [if_neg s.lt.ne]; exact h c j' t' s r hr
  · simp only [if_true]; exact ⟨hc r hr, ⟨q, rfl, hq⟩, rfl⟩

theorem spot_cons {l : Opened G} (h : Full l d) {y} (hy : l.lookup y.1 = none) : spotOf name k (y :: l) d = spotOf name k l d := by
  simp only [spotOf, spot, point]
  refine congrArg (fun s => (_, _, s)) (sum_congr rfl fun i hi => ?_)
  split_ifs with hc
  · rfl
  · rw [show y = (y.1, y.2) from rfl, look_cons, if_neg fun e => by have := h i (mem_sdiff.2 ⟨hi, hc⟩); rw [e, hy] at this; cases this]
theorem point_eq (hG : G.Ok) (hk : Keys k x) {r : Common G} {ρ' : ℕ} {i₀} (hn : d.1.new = G.on ρ')
    (hp : u.notes.Passes (keysOf k (.inl (half d.1))) i₀ .four d r) (hj : j ∈ d.1.new \ G.C) (hx : place (half d.1) j = x) :
    (name d.near, Echo.four, ∑ i ∈ d.1.new, piece (r.aux i)) = spotOf name k u.notes.opened d.near := by
  simp only [spotOf, spot, point, reader, Digest.near_near, Digest.near_fst, Echo.pieces]
  refine congrArg (fun s => (_, _, s)) (sum_congr rfl fun i hi => ?_)
  split_ifs with hi'
  swap
  · rw [Notes.opened, lookup_map, passes_sent hp (mem_sdiff.2 ⟨hi, hi'⟩)]; rfl
  obtain ⟨a, h1, h2⟩ := hp.2 (.inl rfl) i hi
  have ne : place (half d.1) i ≠ x := fun e => (mem_sdiff.1 hj).2
    (place_inj hG _ ρ' (mem_coe.2 (hn ▸ hi)) (mem_coe.2 (hn ▸ (mem_sdiff.1 hj).1)) (e.trans hx.symm) ▸ hi')
  have e := hk _ i hi' ne _ _ _ h2
  have aux : d.near.2.getLast?.elim [] (·.aux i) = d.2.getLast?.elim [] (·.aux i) := by
    obtain ⟨f, q, hf⟩ := d.near_getLast?
    rw [q]
    cases d.2.getLast? with
    | none => rfl
    | some r => exact (hf r).2.2.2 i hi
  simp only [pledged, aux]
  rw [← e, piece, piece, h1, List.take_of_length_le (Digits.list_length a).le]
theorem Live.fix (hG : G.Ok) (hk : Keys k x) (h : Live F name ρ k π x bad u w n S sets)
    (hs : (seenOf w)[c]? = some (j, d, some .four)) {q r} (hq : u.rings.lookup c = some q) (hp : u.notes.Passes q.four j .four d r)
    {v : Val G} (hg : ∀ v', S (name d.near, .four, ∑ i ∈ d.1.new, piece (r.aux i)) = some v' → v = v') :
    Full u.notes.opened d.near ∧ ∀ y ∈ sets, y.1 = d.near → v.2 = y.2.2.2 := by
  obtain ⟨-, -, -, -, ρ', hρ', hn⟩ := waits_four hG h.reach.tame hs
  obtain ⟨-, ⟨q', hq', e⟩, -⟩ := h.rings c j d.1 (head_seen hs) ρ' hρ'
  obtain rfl := Option.some.inj (hq.symm.trans hq')
  refine ⟨passes_full hp, fun y hy e' => ?_⟩
  obtain ⟨-, -, s2, s3, ⟨i, hi, s4⟩, -⟩ := h.set y hy
  rw [e'] at s3 hi s4
  rw [Digest.near_fst] at hi s4
  rw [hg y.2.2 (by rw [point_eq hG hk hn (e ▸ hp) hi s4, ← s3, s2])]

section
variable {e : Echo} {l : List ℕ} (hu : u.notes.opened.lookup (j, e, d) = none) (e1 : u'.notes.sent = ((j, e, d), l) :: u.notes.sent)
  (e2 : u'.rings = u.rings) (e3 : u'.drawn = u.drawn)
include e1 in
theorem opened_cons : u'.notes.opened = ((j, e, d), piece l) :: u.notes.opened := by rw [Notes.opened, e1]; rfl
include e1 in
theorem closer_cons (d' : Digest G) : u'.closer d' = if (e, d) = (.four, d') then some (place (half d'.1) j) else u.closer d' := by
  rw [Book.closer, e1, List.find?_cons]
  split_ifs with q
  · simp only [q, decide_true, Option.map_some]; rfl
  · simp only [q, decide_false, Book.closer]
include e1 in
theorem full_back {d' : Digest G} (q : (e, d) ≠ (.four, d')) (a : Full u'.notes.opened d') : Full u.notes.opened d' := fun i hi => by
  have := a i hi
  rwa [opened_cons e1, look_cons, if_neg fun z => q (Prod.mk.inj z).2.symm] at this
include hu e1 e2 e3
theorem Live.opened (h : Live F name ρ k π x bad u w n S sets) (tag : e = .four → (w.nearTag .four d j).isSome)
    (last : e = .four → Full u'.notes.opened d → place (half d.1) j ≠ x) : Live F name ρ k π x bad u' w n S sets := by
  have o := opened_cons e1
  refine ⟨h.reach, fun d' g m => o ▸ (h.clean d' g m).cons _, fun i d' m => ?_, h.count, fun y hy => ?_, h.only,
    fun d' a b => ?_, ?_⟩
  · rw [o, look_cons] at m
    split_ifs at m with q
    exacts [by cases q; exact tag rfl, h.sent i d' m]
  · obtain ⟨s0, s1, s2, s3, s4⟩ := h.set y hy
    exact ⟨s0, o ▸ s1.cons _, s2, by rw [o, spot_cons s1 hu, s3], s4⟩
  · rw [closer_cons e1] at b
    split_ifs at b with q
    · cases q; exact absurd (Option.some.inj b) (last rfl a)
    · exact h.closed d' (full_back e1 q a) b
  · unfold Ringed; rw [e2, e3]; exact h.rings
end
theorem Live.room (hG : G.Ok) (h : Live F name ρ k π x bad u w n S sets) (hj : j ∈ d.1.new \ G.C)
    (hu : u.notes.opened.lookup (j, .four, d) = none) (s : w.Ripe d) (hn : d.near = d) :
    w.fours.lookup d = none ∧ d ∉ sets.map (·.1) ∧ n < G.R := by
  have no (a : Full u.notes.opened d) : False := by have := a j hj; rw [hu] at this; cases this
  have out : d ∉ sets.map (·.1) := fun m => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m
    exact no (h.set y hy).2.1
  refine ⟨Option.eq_none_iff_forall_ne_some.2 fun g m => no (h.clean d g m), out, ?_⟩
  have := h.reach.count hG (List.nodup_cons.2 ⟨out, h.count.2⟩) (List.forall_mem_cons.2 ⟨⟨s, hn⟩, fun d' m => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m
    exact (h.set y hy).1⟩)
  rw [List.length_cons, List.length_map, ← h.count.1] at this
  exact this
theorem Live.fresh (hG : G.Ok) (h : Live F name ρ k π x bad u w n S sets) (hj : j ∈ d.1.new \ G.C) {l}
    (hu : u.notes.opened.lookup (j, .four, d) = none) (e1 : u'.notes.sent = ((j, .four, d), l) :: u.notes.sent)
    (e2 : u'.rings = u.rings) (e3 : u'.drawn = u.drawn) (s : w.Ripe d) (hn : d.near = d)
    (full : Full u'.notes.opened d) (hx : place (half d.1) j = x) {p} (hp : p = spotOf name k u'.notes.opened d) (hS : S p = none)
    {v : Val G} (hg : ∀ r ∈ d.1.to, v.2 ∉ bad r (w.points ρ (strs k d.1) d)) :
    Live F name ρ k π x bad u' w (n + 1) (Function.update S p (some v)) ((d, p, v) :: sets) := by
  have o := opened_cons e1
  obtain ⟨hf, out, -⟩ := h.room hG hj hu s hn
  refine ⟨h.reach, fun d' g m => o ▸ (h.clean d' g m).cons _, fun i d' m => ?_,
    ⟨by rw [h.count.1]; rfl, List.nodup_cons.2 ⟨out, h.count.2⟩⟩, fun y hy => ?_, fun p' g' m => ?_, fun d' a b => ?_, ?_⟩
  · rw [o, look_cons] at m
    split_ifs at m with q
    exacts [by cases q; exact s.2.1 j hj, h.sent i d' m]
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨⟨s, hn⟩, full, Function.update_self .., hp, ⟨j, hj, hx⟩, hg, fun g q => nomatch hf.symm.trans q⟩
    · obtain ⟨s0, s1, s2, s3, s4⟩ := h.set y hy
      exact ⟨s0, o ▸ s1.cons _, (Function.update_of_ne (fun e => by rw [e, hS] at s2; cases s2) _ _).trans s2,
        by rw [o, spot_cons s1 hu, s3], s4⟩
  · by_cases q : p' = p
    exacts [q ▸ List.mem_cons_self, List.mem_cons_of_mem _ (h.only p' g' ((Function.update_of_ne q _ _).symm.trans m))]
  · rw [closer_cons e1] at b
    split_ifs at b with q
    exacts [by cases q; exact List.mem_cons_self, List.mem_cons_of_mem _ (h.closed d' (full_back e1 q a) b)]
  · unfold Ringed; rw [e2, e3]; exact h.rings
theorem Live.miss (h : Live F name ρ k π x bad u w n S sets) : ¬ HitAt ρ bad x u (strs k) w := by
  rintro ⟨d, ⟨r, hr, g, m, hb⟩, hc⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (h.closed _ (h.clean _ _ m) hc)
  obtain ⟨-, -, -, -, -, s5, s6⟩ := h.set y hy
  exact s5 r hr (s6 g m ▸ hb)
end MoulinUnaided.Whole.CrsLayer.Fourth.Close
