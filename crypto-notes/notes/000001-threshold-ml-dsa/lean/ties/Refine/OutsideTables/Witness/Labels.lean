import Refine.OutsideTables.Statement.Keys
import Refine.OutsideTables.Statement.List
/-! # Labels and numbers under a layer key

The model gives each value a stream of its own by its type. In bytes this asks that no two uses of a layer key or of the oracle G share a label, and that no two vectors of one item share a number. -/
noncomputable section
namespace Refine.OutsideTables.Witness
open Aeneas Aeneas.Std Rust outside_tables Refine.SeedEngine Classical
open Refine.Mldsa (read)
open Refine.Frazil (residues signed must drawn)
open Refine.SeedEngine.Large (unpackP)

/-- The six uses of a layer key and the five uses of G have eleven different labels, none empty. -/
theorem labels : ∃ l : Fin 11 → String, (fun i => text (l i)).Injective ∧ (∀ i, text (l i) ≠ []) ∧
    (∀ k x v a j, stream k (.hand x) v a j = prf k (l 0) (x.title ++ le 1 v ++ le 1 a ++ le 1 j)) ∧
    (∀ k kid S v a j, stream k (.enrol kid S) v a j = prf k (l 1) (kid ++ le 8 S ++ le 1 v ++ le 1 a ++ le 1 j)) ∧
    (∀ sh layer x v n O, makerPad sh layer x v n O = total (O.filter (· ≠ sh.me.val)) fun b =>
      (drawQ (prf layer[b]! (l 2) (x.title ++ le 1 v ++ ends sh.me.val b)) n 0).map fun y => signed (sh.me.val < b) y.1) ∧
    (∀ s (o : Opened) d kind i n long, o.pads s d kind i n long = total ((numbers s.record.profile o.S).filter (· ≠ s.me.val)) fun k =>
      (padOf (prf (layerAt s)[k]! (l 3) (d ++ le 1 kind ++ le 1 i ++ ends s.me.val k)) n long).map (signed (s.me.val < k))) ∧
    (∀ k rid shown, ∃ x, ∀ a j, verdictMac k rid shown a j = mac k (l 4) x a j) ∧ (∀ k r, ∃ x, ∀ a j, keyMac k r a j = mac k (l 5) x a j) ∧
    ∀ kid x a, (∀ κ, showing kid x a 0 κ = read (G kid x a (l 6) (kBytes κ)) 0 32 ∧ showing kid x a 1 κ = read (G kid x a (l 7) (kBytes κ)) 0 32) ∧
      (∀ e, commitTo kid x a e = read (G kid x a (l 8) e) 0 64) ∧
      ∀ κ, wrapTape kid x a κ = G kid x a (l 9) (valBytes (6, 0) (κ, 0)) ∧ ∀ κ₁, coverTape kid x a κ κ₁ = G kid x a (l 10) (valBytes (6, 1) (κ, fun _ => κ₁)) :=
  ⟨fun i => "frazil-outside/" ++ ["hand", "enrol", "makers", "pad", "verdict", "key", "show-0", "show-1", "commit", "wrap", "cover"][i], by decide +kernel, by decide +kernel,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => ⟨_, fun _ _ => rfl⟩, fun _ _ => ⟨_, fun _ _ => rfl⟩,
    fun _ _ _ => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩⟩
/-- The streams of a helper and a signer have ten different numbers of one byte: wires and products modulo P and in K, the long vector, the three tokens, the wraps and the seed. They are read at the signer,
and at the helper for an attempt and a coin. -/
theorem streams : ∃ v : Fin 10 → ℕ, v.Injective ∧ (∀ i, v i < 256) ∧
    (∀ p layer j x O, ∀ w ∈ [(1, v 0), (4, v 2)], roundShare p layer j x O w.1 =
      total O fun a => (drawP (stream layer[a]! (.hand x) w.2 a j) (w.1 * rows p) 0).map fun y => spread p O a w.1 y.1) ∧
    (∀ s x, ∃ z O O' i n n', wiresOf s x = share s.record.profile (layerAt s) s.me.val z (v 0, v 1) O i n ∧
      productsOf s x = share s.record.profile (layerAt s) s.me.val z (v 2, v 3) O' i n') ∧
    (∀ p layer j kid S, keyShare p layer j kid S = let z := Home.enrol kid S; let first := (enrollers p S).take (keepers p); do
      let wires ← share p layer j z (v 0, v 1) first 0 132; let products ← share p layer j z (v 2, v 3) (enrollers p S) 0 512
      pure ⟨← total first fun a => (longOf layer[a]! z a j).map (· * fun _ => weight pointQ (-1) (setOf first) a), wires, products⟩) ∧
    (∀ k z a j, longOf k z a j = (drawQ (stream k z (v 4) a j) 1280 0).map (·.1)) ∧
    (∀ k x a j, ∃ u : ℕ → ℕ, u 0 = v 6 ∧ u 1 = v 7 ∧
      tokenOf k x a j = (drawP (stream k (.hand x) (v 5) a j) 6 0).map fun y => (y.1, fun b => drawK (stream k (.hand x) (u b) a j) 0 0)) ∧
    (∀ s x, Opened.tokens s x = total (keepersAt s x).zipIdx fun a => (tokenOf (layerAt s)[a.1]! x.attempt a.1 s.me.val).map fun κ =>
      (fun c => if c / 6 = a.2 then κ.1 (c % 6) else 0,
        fun c => (if c / 2 = a.2 then κ.2 (c % 2) else 0) + drawK (stream (layerAt s)[a.1]! (.hand x.attempt) (v 8) a.1 s.me.val) 0 c)) ∧
    (∀ sh layer O' m fresh y, attemptBytes sh layer O' m fresh y = let p := pro sh; let x := itemOf m 0 y; let τ := m.order.turn.val; let a := sh.me.val; let keeps := a ∈ keepersOf p τ y; do
      let κ ← total (if keeps then O' else []) fun j => tokenOf layer[j]! x a j
      let terms ← if a ∈ makersOf p 1 τ y then makerBytes sh layer O' m fresh y κ else pure []
      let wires ← if a ∈ sendersOf p τ y then row sh layer O' (.hand x) (v 0, v 1) (rows p, 0) (packedSecond sh m y) else pure []
      let products ← row sh layer O' (.hand x) (v 2, v 3) (4 * rows p, 0) (packedLocked sh m y)
      let wrap ← if keeps then row sh layer O' (.hand x) (v 8, v 8) (0, 2 * keepers p) (0, drawK (wrapTape (kidOf sh) x a κ.1) 0) else pure []
      pure (terms ++ wires ++ products ++ wrap, if keeps then showing (kidOf sh) x a 0 (κ.2 0) ++ showing (kidOf sh) x a 1 (κ.2 1) else [])) ∧
    (∀ sh layer O' m i, coinBytes sh layer O' m i = let x := itemOf m 2 i; if sh.me.val ∈ keepersOf (pro sh) m.order.turn.val i then
      commitTo (kidOf sh) x sh.me.val (kBytes (O'.map fun j => drawK (stream layer[j]! (.hand x) (v 9) sh.me.val j) 0 0).sum) else []) ∧
    ∀ s (o : Opened), o.listed s = o.sent s o.first 0 0 (0, keepers s.record.profile)
      (0, fun k => let a := (o.coinKeepers s)[k]!; drawK (stream (layerAt s)[a]! (.hand o.coin) (v 9) a s.me.val) 0 0) :=
  ⟨![0, 1, 2, 3, 4, 6, 7, 8, 9, 10], by decide, by decide, fun _ _ _ _ _ => by simp only [List.forall_mem_cons]; exact ⟨rfl, rfl, nofun⟩,
    fun _ _ => ⟨_, _, _, _, _, _, rfl, rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => ⟨(7 + ·), rfl, rfl, rfl⟩, fun _ _ => rfl,
    fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩
/-- Two pairs of pads share a label and a name or digest: those of the makers for d and y, and those of Open and Respond. Each pair has two numbers of one byte. -/
theorem twice : ∃ u u' k k' : Fin 256, u ≠ u' ∧ k ≠ k' ∧
    (∀ sh layer O' m fresh y κ, makerBytes sh layer O' m fresh y κ = let p := pro sh; let x := itemOf m 0 y; let τ := m.order.turn.val; let r := p.digits.val; do
      let wide := sh.me.val ∈ makersOf p 0 τ y
      let d := noise sh m fresh y 1 + (if wide then image sh (noise sh m fresh y 0) else 0) + (← makerPad sh layer x u 1536 (makersOf p 1 τ y))
      let digits := pack r ((residues 1536 d).map fun d => 2 ^ r * d / q)
      if wide then
        let pad ← makerPad sh layer x u' 1280 (makersOf p 0 τ y)
        let off ← if sh.me.val ∈ keepersOf p τ y then do pure ((← hidden sh layer O' (.hand x)) + (← coverOf (kidOf sh) x sh.me.val κ.1 (κ.2 1))) else pure 0
        pure (digits ++ pack 23 (residues 1280 (noise sh m fresh y 0 + pad - off)))
      else pure digits) ∧
    (∀ s (o : Opened) i x told, o.opens s i x told = do
      let D ← must .Malformed (unpackP 1 told); let c ← must .Order x.pick; need (x.step = .Masked) .Order; let d := toldDigest 3 x.view told
      let v := openForm s.record.profile c.pick.c (← drawn (keyAt s o.S)) D[0]! (← drawn (lockedOf s x)) (← drawn (wiresOf s x)) (← drawn (productsOf s x))
      pure (o.put i { x with step := .Opened, view := d }, ← drawn (o.sent s d k i (4, 1) v))) ∧
    ∀ s (o : Opened) i x, o.respond s i x = (do
      let c ← must .Order x.pick; need (x.step = .Answered) .Order
      let hidden ← drawn (total (keepersAt s x) fun a => longOf (layerAt s)[a]! (.hand x.attempt) a s.me.val); let pads ← drawn (o.pads s x.view k' i (0, 0) 1280)
      pure (pack 23 (residues 1280 (scaledBy c.pick.c (← drawn (keyAt s o.S)).s₁ + hidden + pads.2)))) :=
  ⟨5, 4, 3, 5, by decide, by decide, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
end Refine.OutsideTables.Witness
