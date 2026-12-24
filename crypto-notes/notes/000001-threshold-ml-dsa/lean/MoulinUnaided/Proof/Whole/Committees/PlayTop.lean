import MoulinUnaided.Proof.Shared.LinkWitGate
import MoulinUnaided.Proof.Whole.Committees.PlayPath
import MoulinUnaided.Proof.Whole.Committees.PlayRead
open Moulin.Proof.Late.Wit.Few Moulin.Proof.Wit MoulinUnaided.Box MoulinUnaided.Whole.Pairwise MoulinUnaided.Whole.Pairwise.OnHosts
noncomputable section
namespace MoulinUnaided.Whole.Committees.Play
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open Moulin.Proof.Late.Wit (E W T Board inside zero empty task)
open MoulinUnaided.Whole.Parts.Link.Wit (late Beside)
open MoulinUnaided.Whole.Committees.Wit (hosts)
open MoulinUnaided.Whole.DigestLayer.Lines.Over (Site Level)
open _root_.Common (Tab lazyT Agrees ofCoins)
open _root_.Common (Nothing)
open Moulin.Proof.Late.Wit.Few (Fair)
open MoulinUnaided.Box.More (Unfixed table49)
open Moulin.Proof.Wit (cells strOf)
open MoulinUnaided.Whole.Committees.Wit (facts hosted passes_key covered bytesOf toy Passes)

attribute [local irreducible] crs in
theorem planned [Unfixed] {G : Box.Setup} {α : Type} (m c) {k : Kit G} (last : α → State G → Moulin.Proof.Box.X Bool) {w v b r}
    (h : Honest k (.of k.K w v) b r) :
    let s := every G m c; let d := OnHosts.Drawn.of k.K w v; let ρ := k.number (k.index b) (r.shape d.pk);
    #(G.on ρ) = r.size ∧ G.t ρ = r.t ∧ ∃ l ∈ s.route 0 ρ, ∃ N₀ w₀ v₀ H b₀,
      let π (OG L) : Plan G α := ⟨s, l, k, last, ρ, r.keys, d, N₀, .of k.K w₀ v₀, H, table49, OG, b₀, strOf Moulin.Proof.Wit.cells G, L⟩
      ∀ OG L₀, Moulin.Proof.Late.Wit.Few.Fair (late (π OG L₀).link) ρ (.of k.K w₀ v₀) ∧ ∀ L, Shape (π OG L₀) L → Good (π OG L) b := by
  intro s d ρ
  obtain ⟨⟨room, hR, pass, hn, cap, hct, -⟩, clean⟩ := h
  obtain ⟨sh, ht, -⟩ := facts room pass
  have ok := room.1
  have size : #(G.on ρ) = r.size := (sh.counts (ok.2 ρ).1).1
  have apart : Disjoint (G.on ρ) G.C := disjoint_left.2 fun j hj hc => notMem_empty _ (clean ▸ (sh.2.2.2 j hj).1 hc)
  have free {i} (hi : i ∈ G.on ρ) : i ∈ G.on ρ \ G.C := mem_sdiff.2 ⟨hi, disjoint_left.1 apart hi⟩
  obtain ⟨a, ha⟩ : (G.on ρ).Nonempty := card_pos.1 (size ▸ lt_of_lt_of_le two_pos (pass.2.1.1.trans pass.2.1.2.1))
  obtain ⟨a₀, -, pa⟩ := hosted pass sh (free ha)
  let H (i : Box.Party G) := (Wit.hosts d.pk ρ r.keys i).getD a₀
  have host (i) (hi : i ∈ G.on ρ) : Wit.hosts d.pk ρ r.keys i = some (H i) := by
    obtain ⟨x, hx, -⟩ := hosted pass sh (free hi)
    exact (show H i = x from congrArg (·.getD a₀) hx) ▸ hx
  let N₀ : Pairwise.Hosts (E G) := ⟨id, fun _ _ => 1⟩
  let n (x : Pairwise.Slot N₀) : Fin k.N.cap :=
    if q : order ρ x.sender x.receiver < k.N.cap then ⟨_, q⟩ else ⟨0, room.2.2.2.2⟩
  obtain ⟨b₀, hb, rd⟩ := Parts.Link.Wit.exists_block ((serves G).2.2.2 ok) (s := strOf Moulin.Proof.Wit.cells G)
    (lawM_string (G := eng G) 0 ▸ Small.lone_mem _) ρ
  refine ⟨size, sh.1, _, rfl, N₀, fun i => w (H i), fun x => v (H x.receiver, n x), H, b₀, fun OG L₀ => ?_⟩
  have F (D) : Moulin.Proof.Late.Wit.Few.Fair (late ⟨k.nb, N₀, D, k.K, k.A d.pk, k.f, k.pk⟩) ρ (.of k.K (fun i => w (H i)) fun x => v (H x.receiver, n x)) :=
    ⟨ok, ht, apart, ⟨hR, room.2.2.2.1, size ▸ hn, fun _ _ => one_pos⟩, fun i => by
      show k.K.key (d.pk (H i))
      by_cases hi : i ∈ G.on ρ
      · obtain ⟨x, hx, px⟩ := hosted pass sh (free hi)
        rw [show H i = x from congrArg (·.getD a₀) hx, px]
        exact passes_key pass sh hi
      · rw [show H i = a₀ from congrArg (Option.getD · a₀) (if_neg fun q => hi (mem_sdiff.1 q).1 : Wit.hosts d.pk ρ r.keys i = none), pa]
        exact passes_key pass sh ha, fun x => hct (H x.receiver, n x)⟩
  refine ⟨F _, fun L q => ⟨⟨_, _, rfl, F _⟩, ⟨rfl, rfl⟩, ⟨hb, rd _⟩, covered ok (free ha) m c rfl, fits_of q apart
    (size ▸ ⟨pass.2.1.2.2.1.trans (by decide), cap⟩) host (fun _ => ⟨rfl, rfl⟩)
    (fun i hi i' hi' e => Wit.apart pass sh ok (free hi) (free hi') (host i hi) ((host i' hi').trans (congrArg some e.symm))) rfl fun x j e => ?_,
    opens rfl rfl pass rfl rfl⟩⟩
  have lt : order ρ x.sender x.receiver < k.N.cap := e.ge.trans_lt j.2
  obtain rfl : j = n x := (Fin.ext e : j = ⟨_, lt⟩).trans (dif_pos lt).symm
  rfl
theorem met_toy : ∃ (G : Box.Setup) (k : Kit G) (w : _), k.K = toy ∧ let d := OnHosts.Drawn.of k.K w 0;
    (∃ b r, Honest k d b r ∧ r.t = 3 ∧ r.size = 3) ∧ ∃ b r, Honest k d b r ∧ Pairs k r ∧ r.size = 3 ∧
      ∃ i ∈ G.on (k.number (k.index b) (r.shape d.pk)), ∃ j ∈ G.on (k.number (k.index b) (r.shape d.pk)), i < j := by
  obtain ⟨G, k, ok, hc, hk, -, h1, h2, h3, h4, h6, -⟩ := Wit.fits ⟨1, 1, 1, 1, 1⟩ 5 3 3 1 toy
    (fun _ _ => Classical.arbitrary _) (fun _ _ => []) fun _ => 0
  have room : Wit.Room k := ⟨ok, hk, by omega, hc.2.2.2.2.ge, by omega⟩
  let w (a : Host k.N) : Pairwise.Wide := fun i => if i.val < a.val then 1 else 0
  let d := OnHosts.Drawn.of k.K w 0
  have clean (x : Fin 256) (hx : x.val < 3) : [x] ∈ Set.range d.pk := ⟨⟨x, by omega⟩, by
    obtain rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    all_goals simp [d, OnHosts.Drawn.of, h6, w]⟩
  have each (t : Fin 256) (ht : t = 2 ∨ t = 3) : Honest k d (bytesOf t 3 32 [[0], [1], [2]]) ⟨t, 3, .c32, [[0], [1], [2]]⟩ := by
    have none : (Committee.shape ⟨t, 3, .c32, [[0], [1], [2]]⟩ d.pk).C = ∅ := eq_empty_of_forall_notMem fun i hi => by
      obtain ⟨lt, q⟩ := Wit.mem_shape.1 hi
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by dsimp only at lt; omega
      all_goals exact q (clean _ (by decide))
    refine ⟨⟨room, hc.1.ge, ⟨?_, ?_, by simp [h6]⟩, by dsimp only; omega, by dsimp only; omega,
      fun x => by simp only [d, OnHosts.Drawn.of, h6]; exact ⟨trivial, rfl⟩, [], by rw [h6]; trivial⟩, none⟩
    · rw [h4]
      rcases ht with rfl | rfl <;> simp [readCommittee, bytesOf, most, List.range_succ]
    · rw [Fit, none]
      rcases ht with rfl | rfl <;> simp [Committee.shape, most]
  refine ⟨G, k, w, h6, ⟨_, _, each 3 (.inr rfl), rfl, rfl⟩, _, _, each 2 (.inl rfl), ⟨rfl, by dsimp only; omega, ?_, ?_⟩, rfl, ?_⟩
  · exact hc.2.1.ge
  · exact hc.2.2.2.1.ge
  letI : Unfixed := ⟨fun _ _ => 0⟩
  obtain ⟨size, -⟩ := planned 0 (fun _ => 0) Wit.idle (each 2 (.inl rfl))
  obtain ⟨i, hi, j, hj, ne⟩ := one_lt_card.1 ((by decide : 1 < 3).trans_eq size.symm)
  exact ne.lt_or_gt.elim (fun l => ⟨i, hi, j, hj, l⟩) fun l => ⟨j, hj, i, hi, l⟩
end MoulinUnaided.Whole.Committees.Play
