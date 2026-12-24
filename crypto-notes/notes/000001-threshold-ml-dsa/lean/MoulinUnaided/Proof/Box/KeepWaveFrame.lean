import MoulinUnaided.Proof.Box.EndPays
import MoulinUnaided.Proof.Box.KeepBaseFrame
import MoulinUnaided.Proof.Box.KeepWaveBox
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common MoulinUnaided.Box.Keep MoulinUnaided.Box.KeepWave
open Shared.Gauss (Chal Key)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {O : Table} {D D' : Duo G} {c : ℕ} {a b : Request G} {P : Finset (Party G)} {key : StoredShare}

theorem Request.took_congr (h : b.start = a.start) : b.took = a.took := by unfold took; rw [h]
theorem Duo.Facts.of_wave (F : D.Facts O) (ha : D.1.s.requests[c]? = some a) (e : D.1.s.runs[a.run]? = some (.batch P key))
    {tags t' S N} (hs : D'.1.s = { D.1.s with requests := D.1.s.requests.set c b, tags := tags })
    (told : D'.1.told = D.1.told) (found : D'.1.found = D.1.found)
    (box : D'.2 = D.2.set key.of { D.holder key.of with tries := t' }) (mv : Moves a.run S N (D.holder key.of).tries t')
    (sub : ∀ i ∈ S, lead P = some a.party ∧ i ∈ a.took)
    (notes : ∀ r i, ¬ (r = a.run ∧ i ∈ S) → D'.1.notes r i = D.1.notes r i) (old : D.1.s.tags ⊆ tags)
    (new : ∀ x ∈ tags, x ∈ D.1.s.tags ∨ x = (b.party, b.run, b.seen, none) ∧ ∀ l yq L, b.seen ≠ .opens l yq :: L)
    (seat : b.party = a.party) (run : b.run = a.run) (start : b.start = a.start) (mu : b.mu = a.mu)
    (wavy : ∃ ts m, .request ts m ∈ b.seen) (out2 : b.out2.isSome → a.out2.isSome)
    (mus : t'.mus = (D.holder key.of).tries.mus ∨ lead P = some a.party ∧ a.out2.isSome ∧ b.out2 = none ∧
      D.1.s.Tagged P a.run a.start ∧ t'.mus = List.replicate #a.took a.mu ++ (D.holder key.of).tries.mus)
    (waved : lead P = some a.party → D'.Waved O b key (D'.known O 0 a.run (.batch P key))) : D'.Facts O := by
  have lt := (F.has e).lt
  have am := List.mem_of_getElem? ha
  have hh := holder_set box lt
  have runs : D'.1.s.runs = D.1.s.runs := by rw [hs]
  have wv : D'.1.s.requests = D.1.s.requests.set c b := by rw [hs]
  have ld (r j) : D'.1.s.Leads r j ↔ D.1.s.Leads r j := by unfold State.Leads; rw [runs]
  have g : D.Grows D' := ⟨by rw [box, List.length_set], fun of _ => by rw [hh]; split_ifs with h <;> simp only [h, and_self],
    fun _ _ => by rw [runs], fun _ _ => by rw [told], by rw [hs]; exact old, by rewrite [found]; exact List.Subset.refl _⟩
  have get (of r i) (n : ¬ (r = a.run ∧ i ∈ S)) :
      (D'.holder of).tries.get (blockNo r i) i.2 = (D.holder of).tries.get (blockNo r i) i.2 := by
    rw [hh]; split_ifs with h
    · rw [h]; exact mv.other r i n
    · rfl
  let f (x : Request G) := (x.run, x.party, x.start, x.mu)
  have same : D'.1.s.requests.map f = D.1.s.requests.map f := by rw [wv]; exact map_set_same f ha (by simp only [f, seat, run, start, mu])
  have back (x) (hx : x ∈ D'.1.s.requests) : ∃ y ∈ D.1.s.requests, f y = f x := List.mem_map.1 (same ▸ List.mem_map_of_mem hx)
  have forth (x) (hx : x ∈ D.1.s.requests) : ∃ y ∈ D'.1.s.requests, f y = f x := List.mem_map.1 (same ▸ List.mem_map_of_mem hx)
  have signs {of x} (hx : x ∈ D.1.s.requests) (s : D.1.s.Signs x of) : ∃ y ∈ D'.1.s.requests, D'.1.s.Signs y of ∧ y.mu = x.mu := by
    obtain ⟨y, hy, z⟩ := forth x hx
    simp only [f, Prod.mk.injEq] at z
    have := g.signs s
    exact ⟨y, hy, by unfold State.Signs at this ⊢; rwa [z.1, z.2.2.1], z.2.2.2⟩
  have hid (k) (h : (if D.1.s.Leads a.run a.party ∧ b.out2.isSome then #a.took else 0) + k ≤
      if D.1.s.Leads a.run a.party ∧ a.out2.isSome then #a.took else 0) : D'.1.s.hidden + k ≤ D.1.s.hidden := by
    simp only [State.hidden, ld, wv]
    exact sum_set_le _ (by rwa [run, seat, Request.took_congr start]) ha
  have hid0 : D'.1.s.hidden ≤ D.1.s.hidden := hid 0 (by
    split_ifs with h h'
    exacts [le_rfl, absurd ⟨h.1, out2 h.2⟩ h', Nat.zero_le _, le_rfl])
  refine F.of_waves g (by rw [box, List.length_set]) runs told (by rw [hs]) (by rw [hs]) (by rw [hs]) (by rw [hs])
    (by rw [hs]) (by rw [hs]; exact F.counts.2.2.2.2.2) (fun x hx => ?_) (fun k hk => ?_) (fun r P' key' j e' l p hp => ?_)
    (fun x hx => ?_) (fun x hx P' key' e' l => ?_) ?_ (fun of k hk m hm => ?_) fun x hx => ?_
  · rw [hs] at hx
    exact (new x hx).imp_right fun ⟨y, z⟩ => y ▸ ⟨run ▸ lt_runs e, wavy, rfl, z⟩
  · rw [runs, show D'.1.s.reshares = D.1.s.reshares by rw [hs], show D'.1.s.batches = D.1.s.batches by rw [hs],
      show D'.1.s.met = D.1.s.met by rw [hs]]
    rcases List.mem_or_eq_of_mem_set (box ▸ hk) with hk | rfl
    · obtain ⟨y1, y2, y3, y4, y5, y6, y7⟩ := F.keys k hk
      exact ⟨y1, y2, y3, y4, y5, y6, by omega⟩
    obtain ⟨y1, y2, y3, y4, y5, y6, y7⟩ := F.keys _ (holder_mem lt)
    refine ⟨y1, y2, y3, y4, fun x hx => ?_, ?_, ?_⟩
    · obtain ⟨y, hy, z⟩ := List.mem_map.1 (mv.nos ▸ List.mem_map.2 ⟨x, hx, rfl⟩ : x.1 ∈ (D.holder key.of).tries.blocks.map (·.1))
      exact z ▸ y5 y hy
    · have := congrArg List.length mv.nos
      simp only [List.length_map] at this
      exact this ▸ y6
    · show t'.mus.length + _ ≤ _
      rcases mus with m | ⟨l, o, o', -, m⟩ <;> rw [m]
      · omega
      · have := hid #a.took (by simp [o, o', (State.leads_iff e).2 l])
        rw [List.length_append, List.length_replicate]; omega
  · have x := F.pooled r P' key' j e' l p hp
    refine x.congr (fun i hi => ?_) fun y hy er ly => ?_
    · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hi
      have n : ¬ (r = a.run ∧ i ∈ S) := fun z => (x.tries i t ht).2.2.2 a am z.1.symm
        (z.1 ▸ ⟨_, e, (sub i z.2).1⟩) (sub i z.2).2
      exact ⟨by unfold Duo.At; rw [get _ _ _ n]; exact id, by rw [notes _ _ n]⟩
    · obtain ⟨z, hz, ez⟩ := back y hy
      simp only [f, Prod.mk.injEq] at ez
      exact .inr ⟨z, hz, ez.1.trans er, ez.2.1 ▸ (ld ..).1 ly, Request.took_congr ez.2.2.1.symm⟩
  · obtain ⟨z, hz, ez⟩ := back x hx
    exact (congrArg (·.1) ez : z.run = x.run) ▸ F.started z hz
  · rcases mem_set_cases (wv ▸ hx) with rfl | ⟨c', n, hc⟩
    · rw [run] at e' ⊢
      cases e.symm.trans e'
      exact waved (seat ▸ l)
    · have xm := List.mem_of_getElem? hc
      refine (F.waved x xm P' key' e' l).grows g (lt_runs e') (F.has e').lt fun i hi => ?_
      have n : ¬ (x.run = a.run ∧ i ∈ S) := fun z => disjoint_left.1 (pairwise_at F.apart
        (fun _ _ h r l l' => (h r.symm l' l).symm) n hc ha z.1 ⟨_, e', l⟩ ⟨_, e, (sub i z.2).1⟩) hi (sub i z.2).2
      exact ⟨get _ _ _ n, notes _ _ n⟩
  · let f' (x : Request G) := (x.run, x.party, x.took)
    let R (x y : ℕ × Party G × Finset Tn) := x.1 = y.1 → D.1.s.Leads x.1 x.2.1 → D.1.s.Leads y.1 y.2.1 → Disjoint x.2.2 y.2.2
    refine (List.pairwise_map (f := f') (R := R)).1 ?_
    rw [wv, map_set_same f' ha (by simp only [f', seat, run, Request.took_congr start])]
    exact List.pairwise_map.2 F.apart
  · have old (k) (hk : D.2[of]? = some k) (hm : m ∈ k.tries.mus) : ∃ y ∈ D'.1.s.requests, D'.1.s.Signs y of ∧ y.mu = m :=
      let ⟨y, hy, s, z⟩ := F.signed of k hk m hm; z ▸ signs hy s
    rcases set_cases (box ▸ hk) with ⟨rfl, rfl⟩ | ⟨-, hk⟩
    · change m ∈ t'.mus at hm
      rcases mus with z | ⟨l, -, -, t, z⟩ <;> rw [z] at hm
      · exact old _ (Duo.holder_at lt) hm
      · rcases List.mem_append.1 hm with hm | hm
        · exact (List.eq_of_mem_replicate hm) ▸ signs am ⟨_, e, rfl, ⟨_, lead_mem l⟩, t⟩
        · exact old _ (Duo.holder_at lt) hm
    · exact old k hk hm
  · rcases List.mem_or_eq_of_mem_set (wv ▸ hx) with hx | rfl
    · exact F.wavy x hx
    · exact wavy

theorem Duo.Facts.of_turn (F : D.Facts O) (ha : D.1.s.requests[c]? = some a) {tags} (old : D.1.s.tags ⊆ tags)
    (new : ∀ x ∈ tags, x ∈ D.1.s.tags ∨ x = (b.party, b.run, b.seen, none) ∧ ∀ l yq L, b.seen ≠ .opens l yq :: L)
    (seat : b.party = a.party) (run : b.run = a.run) (start : b.start = a.start) (mu : b.mu = a.mu)
    (wavy : ∃ ts m, .request ts m ∈ b.seen) (out2 : b.out2.isSome → a.out2.isSome)
    (waved : ∀ P key, D.1.s.runs[a.run]? = some (.batch P key) → lead P = some a.party →
      D.Waved O b key (D.known O 0 a.run (.batch P key))) :
    (D.set { D.1.s with requests := D.1.s.requests.set c b, tags := tags }).Facts O := by
  obtain ⟨P, key, e⟩ := F.started a (List.mem_of_getElem? ha)
  exact F.of_wave ha e (N := fun _ _ _ => True) rfl rfl rfl (set_again (Duo.holder_at (F.has e).lt)).symm .refl nofun
    (fun _ _ _ => rfl) old new seat run start mu wavy out2 (.inl rfl) fun l =>
      (waved P key e l).congr rfl rfl rfl fun _ _ => ⟨rfl, rfl, fun _ => id⟩
end MoulinUnaided.Box
