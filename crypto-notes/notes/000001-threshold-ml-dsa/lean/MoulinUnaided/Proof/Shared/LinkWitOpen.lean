import MoulinUnaided.Proof.Shared.LinkWitSound
import MoulinUnaided.Proof.Whole.Crs.Law
open _root_.Common Moulin.Engine MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Engine.Shared.Carry
open Classical Finset MoulinUnaided.Engine.Witness.Walk MoulinUnaided.Engine.Witness.Enter
open _root_.Common (ofCoins Two)
open _root_.Common (Nothing)
open MoulinUnaided.Whole.SeedLayer (Taking lower)
open MoulinUnaided.Whole.KeyStore (Source)
open MoulinUnaided.Whole.CrsLayer (Block Cell2 Tell textT stepT)
open MoulinUnaided.Whole.LatticeCommit (seenOf ComKeys)
variable {G : Setup} {F : Face G} {α α' β : Type} {W : Keyed F α} {K : Taking F.numbered α'} {ρ : Rules G}
  {OK : (z : W.K.Z) → W.K.V z} (OK' : (z : K.Z) → K.V z) (OG : Point G → Val G) (b₀ : Block) {s : Crs G} (D : Finset (Fin 256))

def cells : (y : Point G ⊕ Option Piece) → Cell2 G y | .inl p => OG p | .inr _ => b₀
def low : (y : (Point G ⊕ Option Piece) ⊕ K.Z) → Two (Cell2 G) K.V y | .inl p => cells OG b₀ p | .inr y => OK' y
def mid : (y : Empty ⊕ (K.Z ⊕ (Point G ⊕ Option Piece))) → Two Nothing (Two K.V (Cell2 G)) y
  | .inl e => e.elim | .inr (.inl y) => OK' y | .inr (.inr p) => cells OG b₀ p
abbrev ground (w : World G) (z : K.σ) : Whole.CrsLayer.Under D K := (w, z, none, fun _ => none, false)
variable (ρ) in
abbrev Says := Witness.Walk.Under (β := β) (low OK' OG b₀) (Whole.CrsLayer.textT D K ρ.numbered 0)
variable {OK' OG b₀ D} {w w' : World G} {z z₁ : W.K.σ} {z' z₁' : K.σ} {u u' : Notes G} {v v' : Ledger G} {c : ℕ}
theorem walk_step {s' x y} (h : Witness.Walk.Under OK' K.around (ofCoins (answer ρ.numbered (fun _ => s') (real ρ.numbered) x w)) z' (y, w') z₁') :
    Walk (low OK' OG b₀) (stepT D K ρ.numbered s' x (ground D w z')) (y, ground D w' z₁') :=
  Walk.map (fun r : (x.Reply × World G) × K.σ => (r.1.1, r.1.2, r.2, (ground D w z').2.2))
    (Walk.via (fun y => Walk.call (O := low OK' OG b₀) (.inr y)) h)
theorem say {x y} (h : Witness.Walk.Under OK' K.around (ofCoins (answer ρ.numbered (fun _ => noStr) (real ρ.numbered) x w)) z' (y, w') z₁') :
    Says ρ OK' OG b₀ D (call (Whole.CrsLayer.Tell.move x)) (ground D w z') y (ground D w' z₁') := Under.call (walk_step h)
theorem say_look : Says ρ OK' OG b₀ D Whole.CrsLayer.look (ground D w z') (seenOf w) (ground D w z') := say (.pure _)
theorem read_block (x) : Walk (low OK' OG b₀) (readG K x (ground D w z').2.2.2) b₀ :=
  Walk.call (O := low OK' OG b₀) (.inl (.inr x))
theorem say_start {j t y} (x : Source) (h : Goes K OK' ρ.numbered (b₀.str b₀) noStr (.start j t) w z' y w' z₁') :
    Says ρ OK' OG b₀ D (call (Tell.start j t x)) (ground D w z') y (ground D w' z₁') := by
  cases x
  exacts [Under.call ((read_block _).bind (walk_step h)), Under.call ((read_block _).bind ((read_block _).bind (walk_step h)))]
theorem say_ring (h : ∀ b, b₀.keys (G := G) b = 0) (x : Source) :
    Says ρ OK' OG b₀ D (call (Tell.ring x)) (ground D w z') (0, 0) (ground D w z') := by
  cases x with
  | fixed b => exact h b ▸ Under.call ((read_block _).map _)
  | string _ _ => exact h false ▸ Under.call ((read_block _).map _)
theorem told {x y t} (h : Tells W ρ s OK OG (call (Whole.LatticeCommit.Tell.move x)) (w, z) y t) :
    Goes (W.on (pure 0)) OK ρ s s x w z y t.1 t.2 := by
  obtain ⟨r, h', e⟩ := walk_map.1 (under_call.1 h)
  cases e
  exact Walk.of_via (O' := Witness.Walk.low OK OG) (e := fun z => call (Sum.inr z)) (fun _ _ => walk_call.1) h'
theorem told_look {y t} (h : Tells W ρ s OK OG Whole.LatticeCommit.look (w, z) y t) : y = seenOf w ∧ t = (w, z) := by
  obtain ⟨e, e'⟩ := under_cpure.1 (told h)
  exact ⟨congrArg Prod.fst e, Prod.ext (congrArg Prod.snd e) e'⟩
theorem lookup_filter {β : Type} (l : List ((ℕ × Fin 4) × β)) {x y : ℕ × Fin 4} (h : y ≠ x) :
    (l.filter (·.1 ≠ x)).lookup y = l.lookup y := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨a, b⟩ := a
    by_cases e : a = x
    · subst e
      rw [List.filter_cons_of_neg (by simp), ih, List.lookup_cons, beq_false_of_ne h]
    · rw [List.filter_cons_of_pos (by simpa using e), List.lookup_cons, List.lookup_cons, ih]
def Opened (w : World G) (c : ℕ) (v v' : Ledger G) : Prop := v'.totals = v.totals ∧
  (∀ p : Prop, (∀ a ∈ w.runs[c]?, a.Leads → p) → Near c p v v') ∧ (∀ m, (∀ a ∈ w.runs[c]?, ∀ n ∈ a.wait.bind (·.1), m ≠ number n) →
    v'.notes.kept.lookup (c, m) = v.notes.kept.lookup (c, m)) ∧ ((∀ a ∈ w.runs[c]?, a.wait = none) → v' = v)
theorem opens_both {l t} (hv : v.notes = notes u)
    (hk : ∀ a ∈ w.runs[c]?, ∀ n ∈ a.wait.bind (·.1), (v.notes.kept.lookup (c, number n)).isSome)
    (h : Tells W ρ s OK OG (Whole.LatticeCommit.opens c u) (w, z) (l, u') t) : t = (w, z) ∧ ∃ v',
      Says ρ OK' OG b₀ D (Whole.CrsLayer.opens c v) (ground D (world w) z') (l, v') (ground D (world w) z') ∧ v'.notes = notes u' ∧
      Opened w c v v' := by
  obtain ⟨_, _, h1, h⟩ := under_bind.1 h
  obtain ⟨rfl, rfl⟩ := told_look h1
  have same : Opened w c v v := ⟨rfl, fun _ _ => .refl, fun _ _ => rfl, fun _ => rfl⟩
  have sn : (seenOf (world w))[c]? = (seenOf w)[c]?.map _ := seen_world ▸ List.getElem?_map ..
  have sw : (seenOf w)[c]? = w.runs[c]?.map _ := List.getElem?_map ..
  rcases ha : w.runs[c]? with _ | a
  · rw [ha] at sw
    rw [sw] at sn
    simp only [sw, Option.map_none] at h
    obtain ⟨e, rfl⟩ := under_pure.1 h
    cases e
    exact ⟨rfl, v, say_look.bind (by simp only [sn, Option.map_none]; exact .pure _), hv, same⟩
  rw [ha] at sw
  rw [sw] at sn
  rcases hn : a.wait.bind (·.1) with _ | n
  · simp only [sw, Option.map_some, hn] at h sn
    obtain ⟨e, rfl⟩ := under_pure.1 h
    cases e
    exact ⟨rfl, v, say_look.bind (by simp only [sn]; exact .pure _), hv, same⟩
  simp only [sw, Option.map_some, hn] at h sn
  have eq : (a.party ∉ n.pieces ((dig a.dg).under n).1 ∨ (v.notes.opened.lookup (a.party, n, (dig a.dg).under n)).isSome) ↔
      (a.party ∉ n.pieces (a.dg.under n).1 ∨ (u.opened.lookup (a.party, n, a.dg.under n)).isSome) := by
    rw [hv, dig_under, opened_notes, show n.pieces (dig (a.dg.under n)).1 = _ from pieces_at _]
  split at h
  · obtain ⟨e, rfl⟩ := under_pure.1 h
    cases e
    exact ⟨rfl, v, say_look.bind (by simp only [sn]; rw [if_pos (eq.2 ‹_›)]; exact .pure _), hv, same⟩
  rename_i no
  obtain ⟨y₀, hy⟩ := Option.isSome_iff_exists.1 (hk a ha n hn)
  have hy' : u.kept.lookup (c, number n) = some y₀ := by rw [← hy, hv]; rfl
  rw [hy'] at h
  obtain ⟨y, _, h2, h⟩ := under_bind.1 h
  obtain ⟨rfl, rfl⟩ := under_pure.1 h2
  obtain ⟨_, h3, e⟩ := under_map.1 h
  cases e
  have et : t = (w, z) := by
    split at h3
    exacts [(under_pure.1 h3).2, congrArg Prod.snd (walk_pure.1 (under_call.1 h3))]
  let d := (dig a.dg).under n
  let v' : Ledger G := { v with
    notes := { v.notes with kept := v.notes.kept.filter (·.1 ≠ (c, number n)), sent := ((a.party, n, d), Whole.LatticeCommit.opening y) :: v.notes.sent }
    moments := if (n ≠ .four ∧ (honest d.1.old).head? = some a.party) ∧ n = .two ∧ d.1.to.isSome then v.moments ++ [c] else v.moments }
  refine ⟨et, v', say_look.bind ?_, by simp only [v', d, hv, notes, dig_under, List.map_cons], rfl, fun p hp => ⟨fun c' ne m =>
    lookup_filter _ fun e => ne (congrArg Prod.fst e), fun _ _ => rfl, ⟨rfl, rfl, rfl⟩, fun c' hc => ?_⟩,
    fun m hm => lookup_filter _ fun e => hm a ha n hn (congrArg Prod.snd e), fun x => by rw [x a ha] at hn; cases hn⟩
  · simp only [sn]
    rw [if_neg (mt eq.1 no)]
    simp only [hy]
    have fin : Says ρ OK' OG b₀ D ((fun _ => (Whole.LatticeCommit.opening y, v')) <$>
        if n = .four ∧ ∀ i ∈ d.1.new \ G.C, (v'.notes.opened.lookup (i, n, d)).isSome then
          call (Whole.CrsLayer.Tell.last d v'.notes.opened) else pure ()) (ground D (world w) z') (Whole.LatticeCommit.opening y, v') (ground D (world w) z') := by
      refine Under.map (a := ()) _ ?_
      split
      exacts [Under.call (.pure _), .pure _]
    split
    · split
      exacts [Under.bind (a := y) (Under.call (.pure _)) fin, Under.bind (.pure y) fin]
    · exact Under.bind (.pure y) fin
  · dsimp only [v'] at hc
    split at hc
    · rename_i now
      refine (List.mem_append.1 hc).imp_right fun x => ⟨List.mem_singleton.1 x, hp a ha ?_⟩
      have := now.1.2
      rwa [show d = dig a.dg from if_neg now.1.1, show (dig a.dg).1.old = _ from at_old _] at this
    · exact .inl hc
end MoulinUnaided.Engine.Shared.Carry
