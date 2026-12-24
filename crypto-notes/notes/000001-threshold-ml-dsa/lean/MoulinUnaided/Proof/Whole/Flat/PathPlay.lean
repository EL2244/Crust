import MoulinUnaided.Proof.Shared.LinkWitJudge
import MoulinUnaided.Proof.Shared.LinkWitStored
import MoulinUnaided.Proof.Whole.Flat.PathBare
import MoulinUnaided.Proof.Whole.Flat.PathRead
import MoulinUnaided.Proof.Whole.Flat.PathSignState
open Common Moulin.Proof MoulinUnaided.Box MoulinUnaided.Engine.Shared MoulinUnaided.Whole.CrsLayer.Any MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.Marking MoulinUnaided.Whole.Pairwise MoulinUnaided.Whole.Parts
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
open Moulin.Proof.Late.Wit (seatsOf began)
open Moulin.Proof.Late.Wit.Few (Fair Keeps)
open MoulinUnaided.Box.More (Unfixed table49)
open Moulin.Proof.Wit (cells strOf)
open MoulinUnaided.Engine.Shared.Carry (Reads)
open MoulinUnaided.Whole.KeyStore (Covered)
variable {G : Box.Setup} {α : Type} (π : Plan G α) (b : Bytes)

structure Good [Unfixed] : Prop where
  fair : ∃ w v, π.dr = .of π.k.K w v ∧ Late.Wit.Few.Fair (late π.link) π.ρ π.dr
  table : π.OK = table49 ∧ π.str = strOf Wit.cells G
  block : π.b₀.1 = 0 ∧ ∀ t : Moulin.Engine.Task (E G), t.old ⊆ G.on π.ρ → Carry.Reads (Layouts.rules G π.k.nb) π.b₀ π.str t
  covered : KeyStore.Covered (G := eng G) ∅ false π.ρ
  early : Early π.s G π.ρ
  fits : π.Fits
  opens : ∃ y, Opens π.d b π.ρ y ∧ Three π [] (π.at (zero 0) (empty _)) y
variable {π b} {z : (W G).K.σ} {X : Board (late π.link)} {key : StoredShare}
theorem Good.make [Unfixed] (g : Good π b) (v : Carry.Ledger (E G)) : source true (fun no => (recOf no).run) Marking.Whole
    (Early π.s G) v (task π.ρ) = v.source ∅ (fun no => (recOf no).run) (task π.ρ) := (if_pos fun _ => g.early).trans (if_pos g.covered).symm
theorem source_own {P no n} (h : Marking.Whole no) (v : Carry.Ledger (E G)) : source true (fun no => (recOf no).run)
    Marking.Whole (Early π.s G) v ⟨.batch P π.ρ no n⟩ = v.source ∅ (fun no => (recOf no).run) ⟨.batch P π.ρ no n⟩ := by
  simp [source, CrsLayer.Book.source, h]
theorem made [Unfixed] (g : Good π b) (h : Late.Wit.Few.Keeps (late π.link) π.ρ π.dr π.OG z X key) (pre : X.b.runs <+: π.L) :
    ∃ y σ, Made π.d b π.ρ y key σ ∧ Three π [some (π.ρ, σ, 0)] (π.at z X) y := by
  unfold Late.Wit.Few.Keeps at h
  dsimp only at h
  rw [← g.table.1, ← g.table.2] at h
  obtain ⟨go, ⟨sl, cs, L, B⟩, s₀, wr, e1, e2, e3⟩ := h
  obtain ⟨w, v, hd, F⟩ := g.fair
  have hT : Takes π (· = task π.ρ) [] := by
    constructor <;> rintro _ rfl
    exacts [⟨g.block.2 _ subset_rfl, fun v _ => Link.Wit.fit_make g.covered _ v⟩, g.make]
  obtain ⟨y₁, r₁, B₁⟩ := g.opens
  obtain ⟨y₂, q₂, B₂⟩ := (steps_over g.block.1 hT g.fits go
    ⟨fun y hy => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 (B.runs ▸ hy); rfl, pre⟩).2 y₁ B₁
  obtain ⟨T, q₃, B₃, at'⟩ := asks_all [oracle (.a key.rho)] B₂ fun o ho => List.mem_singleton.1 ho ▸ B₂.asks.1 _
  obtain ⟨x', _, _, b', -, e, -⟩ := B₃.shape
  obtain ⟨σ, c, a1, a2⟩ := Link.Wit.first_gate B b'
  rw [Link.Wit.ledger, ← e] at a1 a2
  obtain ⟨y', σ', c1, c2, -, c4⟩ := Link.Wit.keyed_over (k := π.link) (last := π.last) (w := w) (m := v) g.block.1 (g.block.2 _ subset_rfl)
    g.covered (hd ▸ go) (hd ▸ B) key wr.place
  rw [← hd] at c4
  have st := Link.Wit.stores_of F.ok c1 c4.1 B.out.2 (Late.Wit.beyondClean _ _ _ _ _ _ _ _ B) wr e1 e2 e3 (by
    rw [Many, wr.place.2, F.apart.sdiff_eq_left]; exact F.task.1 π.ρ rfl) c2
  exact ⟨_, σ, ⟨⟨y₁, r₁, q₂.trans q₃⟩, stores_over st c4.1 c2 B₃ (at' _ List.mem_cons_self),
    ⟨0, c, by rw [ledger, a1, wr.place.1, wr.place.2]; rfl, a2⟩, wr.place.2⟩, B₃.regrow (a1 ▸ List.prefix_rfl)⟩
variable (π) in
def Shape (L : List (Started (E G))) : Prop := ∃ l, L = (seatsOf π.ρ).map (began (late π.link) π.ρ) ++ l ∧ ∀ y ∈ l, ∃ P no n N,
  (P ⊆ G.on π.ρ ∧ y.seat ∈ P) ∧ y.task = ⟨.batch P π.ρ no n⟩ ∧
  y.named = DigestLayer.named (Late.stack (late π.link) Late.Wit.idle) y.task (N, 0)
theorem Three.bare [Unfixed] {g₀ y} (B : Three π g₀ (π.at z X) y) (e : π.OK = table49) (sh : Shape π π.L) (pre : X.b.runs <+: π.L) : Bare π.ρ y := by
  obtain ⟨x', born, u', b, e', -⟩ := B.shape
  obtain ⟨v, l, rfl, -⟩ := b.shape
  obtain ⟨-, -, -, -, -, q⟩ := B
  refine ⟨fun o _ h => (q _ _ h).symm.trans (congrFun e o), by rw [e']; exact fun _ h => congrArg Prod.fst (List.mem_singleton.1 h),
    fun x a ha => ?_⟩
  rw [e'] at ha
  change a ∈ (Function.update (Lines.start π.site.Λ) π.l _ x).1.runs at ha
  obtain rfl : x = π.l := Fin.fin_one_eq_zero x
  rw [Function.update_self] at ha
  obtain ⟨l, e₁, hl⟩ := sh
  rcases List.mem_append.1 (e₁ ▸ pre.subset ha) with h | h
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
    exact ⟨Late.Wit.mem_all.1 (Enter.mem_seats.1 hj), nofun, (union_self _).le⟩
  · obtain ⟨P, no, n, N, ⟨sub, seat⟩, e₂, -⟩ := hl a h
    rw [e₂]
    exact ⟨seat, nofun, (union_empty _).le.trans sub⟩
theorem shape_of [Unfixed] {i j m L} (hi : i ∈ G.on π.ρ) (hj : j ∈ G.on π.ρ) (h₀ : Late.Wit.Few.Keeps (late π.link) π.ρ π.dr π.OG z X key)
    (h : Late.Wit.Few.Even.Serves (late π.link) π.ρ π.dr π.OG i j m z X key L) : Shape π L := by
  obtain ⟨no, -, _, _, _, _, _, _, _, _, -, -, -, -, _, _, _, -, -, -, -, -, _, _, _, _, _, _, _, _, _, _, _, _,
    -, -, -, -, -, -, -, -, ⟨N, N', runs⟩, -⟩ := h
  obtain ⟨sl, cs, L, B⟩ := h₀.2.1
  refine ⟨_, B.runs ▸ runs, fun y hy => ?_⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
  exact ⟨_, _, _, N, ⟨insert_subset hi (singleton_subset_iff.2 hj), by simpa using ha⟩, rfl, rfl⟩
theorem signed [Unfixed] {i j m} (g : Good π b) (hi : i ∈ G.on π.ρ) (hj : j ∈ G.on π.ρ)
    (h₀ : Late.Wit.Few.Keeps (late π.link) π.ρ π.dr π.OG z X key) (h : Late.Wit.Few.Even.Serves (late π.link) π.ρ π.dr π.OG i j m z X key π.L) :
    ∃ (y : Spot π.s π.k π.last) (σ : Piece), Made π.d b π.ρ y key σ ∧ SigningAt (Bare π.ρ) π.ρ #(G.on π.ρ) i j m y key σ := by
  have sh := shape_of hi hj h₀ h
  obtain ⟨no, ⟨hno, own⟩, z₂, X₂, f, z₃, X₃, d, dw, ts, a1, g₂, c₃, a2, z₄, X₄, tie, g₄, a3, a4, a5, a6, z₅, X₅, z₆, X₆, z₇, X₇, z₈, X₈, W', gv, sm, v,
    t₅, t₆, t₇, t₈, a7, a8, a9, all, ⟨N, N', runs⟩, l, a10⟩ := h
  have sub : ({i, j} : Finset _) ⊆ G.on π.ρ := insert_subset hi (singleton_subset_iff.2 hj)
  obtain ⟨sl, cs, L, B⟩ := h₀.2.1
  obtain ⟨s₀, wr, -⟩ := h₀.2.2
  rw [← g.table.1, ← g.table.2] at g₂ c₃ g₄ t₅ t₆ t₇ t₈
  obtain ⟨y₁, σ, mk, C₁⟩ := made g h₀ (runs ▸ List.prefix_append _ _)
  have src := Link.Wit.source_batch (k := π.link) (P := {i, j}) (ρ₀ := π.ρ) (n := 4) (σ := σ) (hno ▸ wr.place.1)
  have hT : Takes π (fun x => x = task π.ρ ∨ x = ⟨.batch {i, j} π.ρ no 4⟩) [some (π.ρ, σ, 0)] :=
    ⟨Link.Wit.takes_two (k := π.link) g.block.2 g.covered sub src, by rintro _ (rfl | rfl); exacts [g.make, source_own own]⟩
  have hb := g.block.1
  have w₈ := adds_over hb hT g.fits id id t₈ ⟨fun y hy => by
    have hy : y ∈ X₈.b.runs := hy
    rw [all, runs, B.runs] at hy
    exact (List.mem_append.1 hy).imp (fun h => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 h; rfl)
      fun h => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 h; rfl, all ▸ List.prefix_rfl⟩
  have w₇ := adds_over hb hT g.fits id id t₇ w₈.1
  have w₆ := adds_over hb hT g.fits id id t₆ w₇.1
  have w₅ := adds_over hb hT g.fits id id t₅ w₆.1
  have w₄ := steps_over hb hT g.fits g₄ w₅.1
  have w₃ := shows_over hb hT g.fits id c₃ w₄.1
  obtain ⟨y₂, q₂, C₂⟩ := (steps_over hb hT g.fits g₂ w₃.1).2 y₁ C₁
  obtain ⟨y₃, q₃, C₃⟩ := w₃.2 y₂ C₂
  obtain ⟨y₄, q₄, C₄⟩ := w₄.2 y₃ C₃
  obtain ⟨T₄, q₄', C₄', took⟩ := took_asks (t := ⟨.batch {i, j} π.ρ no 4⟩) hb src
    (fun a ha => a3 a ((mem_union.1 ha).resolve_right (notMem_empty _))) C₄
  obtain ⟨y₅, q₅, C₅⟩ := w₅.2 _ C₄'
  obtain ⟨y₆, q₆, C₆⟩ := w₆.2 y₅ C₅
  obtain ⟨y₇, q₇, C₇⟩ := w₇.2 y₆ C₆
  obtain ⟨y₈, q₈, C₈⟩ := w₈.2 y₇ C₇
  obtain ⟨T, q₉, C₉, asked⟩ := asks_all (l.map oracle) C₈ fun o ho => by
    obtain ⟨o, -, rfl⟩ := List.mem_map.1 ho
    exact C₈.asks.1 o
  refine ⟨y₁, σ, mk, no, hno, y₂, f, y₃, d, dw, ts, a1, q₂, q₃, a2, _, tie, q₄.trans q₄', took, C₄'.inner ▸ a4, C₄'.inner ▸ a5,
    C₄'.inner ▸ a6, y₅, y₆, y₇, y₈, W', gv, sm, v, q₅, q₆, q₇, q₈, _, q₉, C₉.bare g.table.1 sh (all ▸ List.prefix_rfl),
    C₉.clean fun h => h.elim (fun h => by simp [Late.Wit.pack, a7] at h) a8, C₉.inner ▸ a9, fun O hO => a10 O fun y hy => ?_⟩
  exact (hO y _ (asked _ (List.mem_map_of_mem hy))).trans (congrFun g.table.1 y)

def order (ρ : ℕ) (j i : Box.Party G) : ℕ := ((seatsOf ρ).take ((seatsOf ρ).idxOf j)).countP (Pairwise.Keyed (task (G := G) ρ) · i)
theorem fits_of {L} (sh : Shape π L) (apart : Disjoint (G.on π.ρ) G.C) (size : #(G.on π.ρ) ≤ 256 ∧ #(G.on π.ρ) ≤ π.k.N.cap)
    (host : ∀ i ∈ G.on π.ρ, Committees.Wit.hosts π.d.pk π.ρ π.keys i = some (π.H i))
    (keys : ∀ i, π.d.pk (π.H i) = π.dr.pk (π.N₀.host i) ∧ π.d.sk (π.H i) = π.dr.sk (π.N₀.host i))
    (inj : ∀ i ∈ G.on π.ρ, ∀ i' ∈ G.on π.ρ, π.H i = π.H i' → i = i')
    (table : ∀ (s : Pairwise.Slot π.N₀) (m : Fin π.k.N.cap), m.val = order π.ρ s.sender s.receiver →
      π.d.table (π.H s.receiver, m) = π.dr.table s) : Plan.Fits { π with L := L } := by
  obtain ⟨l, rfl, hl⟩ := sh
  have len : (seatsOf (G := G) π.ρ).length = #(G.on π.ρ) := Late.Wit.Few.seats_len
  refine ⟨apart, fun i hi => ⟨host i hi, keys i⟩, inj, size.1, fun y hy => ?_, rfl, fun c y hy s hs k => ?_⟩
  · rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
      exact ⟨(union_self _).le, by rintro _ ⟨⟩; rfl, fun _ _ => rfl⟩
    · obtain ⟨P, no, n, N, ⟨sub, -⟩, e, e'⟩ := hl y hy
      rw [e', e]
      refine ⟨(union_empty _).le.trans sub, nofun, fun name q => ?_⟩
      simp only [DigestLayer.named, DigestLayer.Named.mk.injEq] at q ⊢
      simp [q]
  by_cases lt : c < (seatsOf (G := G) π.ρ).length
  · have e : y = began (late π.link) π.ρ (seatsOf π.ρ)[c] := by
      rw [List.getElem?_append_left (by simpa using lt), List.getElem?_map, List.getElem?_eq_getElem lt] at hy
      exact (Option.some.inj hy).symm
    have o : order π.ρ s.sender s.receiver = Lines.Even.sent ((seatsOf π.ρ).map (began (late π.link) π.ρ) ++ l) c s.receiver := by
      rw [order, hs, e, Lines.Even.sent, List.take_append_of_le_length (by simpa using lt.le), ← List.map_take, List.countP_map,
        show (began (late π.link) π.ρ (seatsOf π.ρ)[c]).seat = (seatsOf π.ρ)[c] from rfl, List.Nodup.idxOf_getElem (xs := seatsOf π.ρ) (Enter.seats_nodup (task π.ρ))]
      rfl
    have small : order π.ρ s.sender s.receiver < π.k.N.cap := by
      rw [o]
      exact ((List.countP_le_length.trans (List.length_take_le ..)).trans_lt (len ▸ lt)).trans_le size.2
    exact ⟨⟨_, small⟩, o, table s _ rfl⟩
  · rw [List.getElem?_append_right (by simpa using not_lt.1 lt)] at hy
    obtain ⟨P, no, n, N, -, e, -⟩ := hl y (List.mem_of_getElem? hy)
    rw [e] at k
    exact (k.2.2.elim (notMem_empty _) (notMem_empty _)).elim
end MoulinUnaided.Whole.Lines.Wit.Play
