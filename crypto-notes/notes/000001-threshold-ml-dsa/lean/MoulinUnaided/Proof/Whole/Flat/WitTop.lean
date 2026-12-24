import MoulinUnaided.Proof.Whole.Flat.PathFly
import MoulinUnaided.Proof.Whole.Flat.PathPlay
import MoulinUnaided.Proof.Whole.Flat.PathSign
open Moulin.Proof.Late.Wit.Few Moulin.Proof.Wit MoulinUnaided.Box MoulinUnaided.Whole.Committees MoulinUnaided.Whole.Pairwise
noncomputable section
namespace MoulinUnaided.Whole.Lines.Wit.Play
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open Moulin.Proof.Late.Wit (E W T Board inside zero empty task)
open MoulinUnaided.Whole.Parts.Link.Wit (late Beside)
open MoulinUnaided.Whole.Committees.Wit (hosts)
open MoulinUnaided.Whole.DigestLayer.Lines.Even (Site Level Begins)
open _root_.Common (Tab lazyT Agrees ofCoins)
open _root_.Common (Nothing)
open Moulin.Proof.Late.Wit.Few (Fair keyPath)
open Moulin.Proof.Late.Wit.Few.Even (signPath)
open MoulinUnaided.Box.More (Unfixed table49)
open Moulin.Proof.Wit (cells strOf)
open MoulinUnaided.Whole.Committees.Wit (facts hosted passes_key)
open MoulinUnaided.Whole.Committees.Play (Honest Pairs)

attribute [local irreducible] crs in
theorem planned [Unfixed] {G : Box.Setup} {α : Type} (s : Places) {k : Kit G} (last : α → State G → Moulin.Proof.Box.X Bool) {w v b r}
    (h : Honest k (.of k.K w v) b r) (h0 : 0 ∈ lines s) :
    let d := OnHosts.Drawn.of k.K w v; let ρ := k.number (k.index b) (r.shape d.pk);
    #(G.on ρ) = r.size ∧ G.t ρ = r.t ∧ ∃ N₀ w₀ v₀ H b₀,
      let π (OG L) : Plan G α := ⟨s, k, last, ρ, r.keys, d, N₀, .of k.K w₀ v₀, H, table49, OG, b₀, strOf Moulin.Proof.Wit.cells G, L⟩
      ∀ OG L₀, Moulin.Proof.Late.Wit.Few.Fair (late (π OG L₀).link) ρ (.of k.K w₀ v₀) ∧ ∀ L, Shape (π OG L₀) L → Good (π OG L) b := by
  intro d ρ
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
  let N₀ : Hosts (E G) := ⟨id, fun _ _ => 1⟩
  let n (x : Pairwise.Slot N₀) : Fin k.N.cap :=
    if q : order ρ x.sender x.receiver < k.N.cap then ⟨_, q⟩ else ⟨0, room.2.2.2.2⟩
  obtain ⟨b₀, hb, rd⟩ := Parts.Link.Wit.exists_block ((serves G).2.2.2 ok) (s := strOf Moulin.Proof.Wit.cells G)
    (lawM_string (G := eng G) 0 ▸ Small.lone_mem _) ρ
  refine ⟨size, sh.1, N₀, fun i => w (H i), fun x => v (H x.receiver, n x), H, b₀, fun OG L₀ => ?_⟩
  have F (D) : Moulin.Proof.Late.Wit.Few.Fair (late ⟨k.nb, N₀, D, k.K, k.A d.pk, k.f, k.pk⟩) ρ (.of k.K (fun i => w (H i)) fun x => v (H x.receiver, n x)) :=
    ⟨ok, ht, apart, ⟨hR, room.2.2.2.1, size ▸ hn, fun _ _ => one_pos⟩, fun i => by
      show k.K.key (d.pk (H i))
      by_cases hi : i ∈ G.on ρ
      · obtain ⟨x, hx, px⟩ := hosted pass sh (free hi)
        rw [show H i = x from congrArg (·.getD a₀) hx, px]
        exact passes_key pass sh hi
      · rw [show H i = a₀ from congrArg (Option.getD · a₀) (if_neg fun q => hi (mem_sdiff.1 q).1 : Wit.hosts d.pk ρ r.keys i = none), pa]
        exact passes_key pass sh ha, fun x => hct (H x.receiver, n x)⟩
  refine ⟨F _, fun L q => ⟨⟨_, _, rfl, F _⟩, ⟨rfl, rfl⟩, ⟨hb, rd _⟩, ⟨fun i hi => (disjoint_left.1 apart (mem_inter.1 hi).1 (mem_inter.1 hi).2).elim, fun _ _ _ => notMem_empty _⟩,
    (congrArg (· ∈ s.set) (show OneWorld.spot G ρ = 0 from Fin.ext (Nat.le_zero.1 (mem_filter.1
      ((Wit.Even.Fly.early room pass).2 0 (by rw [clean]; exact Nat.zero_le _))).2))).mpr h0, fits_of q apart
    (size ▸ ⟨pass.2.1.2.2.1.trans (by decide), cap⟩) host (fun _ => ⟨rfl, rfl⟩)
    (fun i hi i' hi' e => Wit.apart pass sh ok (free hi) (free hi') (host i hi) ((host i' hi').trans (congrArg some e.symm))) fun x j e => ?_,
    opens rfl rfl pass rfl rfl⟩⟩
  have lt : order ρ x.sender x.receiver < k.N.cap := e.ge.trans_lt j.2
  obtain rfl : j = n x := (Fin.ext e : j = ⟨_, lt⟩).trans (dif_pos lt).symm
  rfl
theorem stored_bare [Unfixed] : Later fun {_ _} s {k} last d b _ ρ =>
    ∃ (z : Spot s k last) (key : StoredShare) (x : Piece), Made d b ρ z key x ∧ Bare ρ z := fun G α s k last w v b r h h0 => by
  obtain ⟨-, -, N₀, w₀, v₀, H, b₀, p⟩ := planned s last h h0
  obtain ⟨OG, z, X, key, q⟩ := keyPath G (late ⟨k.nb, N₀, _, k.K, _, k.f, k.pk⟩) _ w₀ v₀ (p (fun _ => Classical.arbitrary _) []).1
  obtain ⟨sl, cs, L, B⟩ := q.2.1
  have e := B.runs.trans (List.append_nil _).symm
  obtain ⟨y, σ, a, C⟩ := made ((p OG []).2 X.b.runs ⟨[], e, nofun⟩) q List.prefix_rfl
  exact ⟨y, key, σ, a, C.bare rfl ⟨[], e, nofun⟩ List.prefix_rfl⟩
theorem signs_bare [Unfixed] : Later fun {G _} s {k} last d b r ρ => Play.Pairs k r → ∀ i ∈ G.on ρ, ∀ j ∈ G.on ρ, i < j → ∀ m,
    ∃ (z : Spot s k last) (key : StoredShare) (x : Piece), Made d b ρ z key x ∧ SigningAt (Bare ρ) ρ r.size i j m z key x :=
  fun G α s k last w v b r h h0 ⟨h1, h2, h3, h4⟩ i hi j hj lt msg => by
  obtain ⟨size, two, N₀, w₀, v₀, H, b₀, p⟩ := planned s last h h0
  obtain ⟨OG, z, X, key, L, q, q'⟩ := signPath G (late ⟨k.nb, N₀, _, k.K, _, k.f, k.pk⟩) _ w₀ v₀ (p (fun _ => Classical.arbitrary _) []).1
    (two.trans h1) (size ▸ h2) h3 h4 i hi j hj lt msg
  obtain ⟨y, σ, a⟩ := signed ((p OG []).2 L (shape_of hi hj q q')) hi hj q q'
  exact ⟨y, key, σ, size ▸ a⟩
end MoulinUnaided.Whole.Lines.Wit.Play
