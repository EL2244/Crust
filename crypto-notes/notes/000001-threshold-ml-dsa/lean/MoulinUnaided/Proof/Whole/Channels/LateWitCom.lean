import MoulinUnaided.Proof.Signer.E.LinkWitWalk
import MoulinUnaided.Proof.Whole.Channels.ComCoinLaw
import MoulinUnaided.Proof.Whole.Channels.LateWitEasy
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Walk
open Classical Finset MoulinUnaided.Whole.LatticeCommit
open _root_.Common (ofCoins Two)
open _root_.Common (Nothing)
variable {G : Setup} {F : Face G} {α β : Type} {name : Digest G → Piece} {W : Keyed F α} {ρ : Rules G}
  (OK : (z : W.K.Z) → W.K.V z) (OG : Point G → Val G) {s : Crs G} {K : ComKeys G} {u u' : Notes G} {w w' : World G} {z z' : W.K.σ}

def low : (y : Point G ⊕ W.K.Z) → Two (fun _ => Val G) W.K.V y | .inl p => OG p | .inr y => OK y
def mid : (y : Empty ⊕ (W.K.Z ⊕ Point G)) → Two Nothing (Two W.K.V fun _ => Val G) y
  | .inl e => e.elim | .inr (.inl y) => OK y | .inr (.inr p) => OG p
variable (name W ρ s K) in
def Acts (x : Act (face F)) (u : Notes G) (w : World G) (z : W.K.σ) (y : Reply x) (u' : Notes G) (w' : World G) (z' : W.K.σ) : Prop :=
  Walk (mid OK OG) ((W.whole name ρ).host x (((s, K), u, w, z), ())) (y, ((s, K), u', w', z'), ())
abbrev Tells (W : Keyed F α) (ρ : Rules G) (s : Crs G) (OK OG) := Under (β := β) (low (W := W) OK OG) (textT W ρ s)
variable {OK OG}
theorem acts {x y} (h : Tells W ρ s OK OG (Whole.LatticeCommit.layer name ρ.nb K (fun j => pledges (K j)) x u) (w, z) (y, u') (w', z')) :
    Acts name W ρ OK OG s K x u w z y u' w' z' :=
  Walk.map (fun r : (Reply x × (W.over name ρ fun _ : Unit => comKeys 0).σ) × Unit => (r.1.1, r.1.2, r.2))
    (Walk.keep (h := (coins G Unit).inner W.K.V) (s := ()) (fun
      | .inl p => ((Walk.call (O := mid OK OG) (.inr (.inr p))).map _).bind (.pure _)
      | .inr y => (Walk.call (O := mid OK OG) (.inr (.inl y))).map _)
      (Walk.map (fun r : (Reply x × Notes G) × World G × W.K.σ => (r.1.1, (s, K), r.1.2, r.2)) h))
theorem tell {x y} (h : Moves (W.on (pure 0)) OK ρ s x w z y w' z') :
    Tells W ρ s OK OG (call (Tell.move x)) (w, z) y (w', z') :=
  Under.call (Walk.map (fun r : (x.Reply × World G) × W.K.σ => (r.1.1, r.1.2, r.2))
    (Walk.via (fun y => Walk.call (O := low OK OG) (.inr y)) h))
theorem tell_look : Tells W ρ s OK OG look (w, z) (seenOf w) (w, z) := tell (.pure _)
theorem acts_move {x : Move (face F)} {y} (h1 : ∀ e d, x ≠ .coin e d) (h2 : ∀ j t, x ≠ .start j t)
    (h3 : ∀ c r a b, x ≠ .reply c r a b) (h : Moves (W.on (pure 0)) OK ρ s x w z y w' z') :
    Acts name W ρ OK OG s K (.move x) u w z (y, []) u w' z' := by
  refine acts ?_
  cases x <;> first | exact absurd rfl (h1 _ _) | exact absurd rfl (h2 _ _) | exact absurd rfl (h3 _ _ _ _) | exact (tell h).map _
theorem acts_start {j t y} (o : Fin 4 → Piece × Bits) (hj : j ∉ G.C) (hn : u.made.length < ρ.nb)
    (h : Moves (W.on (pure 0)) OK ρ s (.start j t) w z (some y) w' z) :
    Acts name W ρ OK OG s K (.move (.start j t)) u w z (some y, own t j (listing (K j) o)) { u with
      made := (w.runs.length, own t j (listing (K j) o)) :: u.made, kept := .ofFn (fun e => ((w.runs.length, e), o e)) ++ u.kept } w' z := by
  refine acts ?_
  simp only [Whole.LatticeCommit.layer]
  rw [if_neg (not_or.2 ⟨hj, hn.not_ge⟩)]
  refine tell_look.bind ((tell h).bind ((Under.sample (b := fun e => ((o e).1, com (K j) (digits (o e).1.val) (o e).2, (o e).2))
    ((PMF.mem_support_map_iff _ _ _).2 ⟨o, PMF.mem_support_uniformOfFintype o, rfl⟩)).bind ?_))
  have e : (List.ofFn fun e => ((o e).1, com (K j) (digits (o e).1.val) (o e).2, (o e).2)).flatMap (·.2.1.list) = listing (K j) o := by
    simp only [listing, List.ofFn_succ, List.ofFn_zero, List.flatMap_cons, List.flatMap_nil]
  simp only [e, seenOf, List.length_map]
  exact .pure _
theorem acts_both {j t y} (o : Fin 4 → Piece × Bits) (hj : j ∉ G.C) (hn : u.made.length < ρ.nb) (h1 : j ∈ t.old) (h2 : j ∈ t.new)
    (h : Moves (W.on (pure 0)) OK ρ s (.start j t) w z (some y) w' z) :
    Acts name W ρ OK OG s K (.move (.start j t)) u w z (some y, listing (K j) o) { u with
      made := (w.runs.length, listing (K j) o) :: u.made, kept := .ofFn (fun e => ((w.runs.length, e), o e)) ++ u.kept } w' z := by
  have := acts_start (name := name) (OG := OG) (K := K) o hj hn h
  rwa [own_both h1 h2] at this
def Shows (u : Notes G) (c : ℕ) (j : Party G) (d : Digest G) (e : Option Echo) (l : List ℕ) (u' : Notes G) : Prop :=
  (e = none ∧ l = [] ∧ u' = u) ∨ ∃ n ∈ e, ∃ y, j ∈ n.pieces d.1 ∧ d.under n = d ∧ u.opened.lookup (j, n, d) = none ∧
    (u.kept.lookup (c, number n) = none ∨ u.kept.lookup (c, number n) = some y) ∧ l = Whole.LatticeCommit.opening y ∧
    u' = { u with kept := u.kept.filter (·.1 ≠ (c, number n)), sent := ((j, n, d), Whole.LatticeCommit.opening y) :: u.sent }
theorem tell_opens {c j d e l} (hs : (seenOf w)[c]? = some (j, d, e)) (h : Shows u c j d e l u') :
    Tells W ρ s OK OG (Whole.LatticeCommit.opens c u) (w, z) (l, u') (w, z) := by
  refine tell_look.bind ?_
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨n, rfl, y, h1, h2, h3, h4, rfl, rfl⟩
  · simp only [hs]; exact .pure _
  · simp only [hs, h2, h1, h3, not_true, Option.isSome_none, Bool.false_eq_true, or_self, if_false]
    refine Under.bind (a := y) (s' := (w, z)) (by
      rcases h4 with h4 | h4 <;> rw [h4]
      exacts [Under.sample (PMF.mem_support_uniformOfFintype y), .pure y]) (Under.map (a := ()) _ ?_)
    split
    exacts [.pure _, Under.call (.pure _)]
theorem acts_reply {c j d e r held off y d' e' l} (hs : (seenOf w)[c]? = some (j, d, e))
    (h2 : d.2 = [] → u.made.lookup c = some (r.aux j)) (h5 : ∀ n ∈ e, u.Passes K j n d r) (ho : j ∈ d.1.old)
    (h : Moves (W.on (pure 0)) OK ρ s (.reply c r held off)
      (e.elim w fun n => w.fix n d (OG (name d.near, n, ∑ i ∈ n.pieces d.1, piece (r.aux i)))) z y w' z)
    (hs' : (seenOf w')[c]? = some (j, d', e')) (hu : Shows u c j d' e' l u') :
    Acts name W ρ OK OG s K (.move (.reply c r held off)) u w z (y, l) u' w' z := by
  refine acts ?_
  simp only [Whole.LatticeCommit.layer]
  refine tell_look.bind ?_
  simp only [hs]
  rw [if_neg fun h => h.2 (h2 h.1)]
  rcases e with _ | n
  · exact (tell h).bind ((tell_opens hs' hu).map _)
  · dsimp only
    rw [if_pos (h5 n rfl), if_pos (.inr ho)]
    exact (Under.call ((Walk.call (O := low OK OG) (.inl _)).map _)).bind ((Under.call (.pure _)).bind
      ((tell h).bind ((tell_opens hs' hu).map _)))
end MoulinUnaided.Engine.Witness.Walk
