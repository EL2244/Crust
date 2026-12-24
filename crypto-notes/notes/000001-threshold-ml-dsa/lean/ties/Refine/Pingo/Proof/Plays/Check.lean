import Refine.Pingo.Proof.Plays.Frame
/-! # A proof as bytes, and its check -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open _root_.Pingo.Relation (Entry Leaf Later Shared)
open _root_.Pingo renaming Stage → MStage, Pool → MPool, Block → MBlock, Roots → MRoots, Pick → MPick, Proof → MProof
open Refine.Pingo.Signer (sizes leafOf kappaWidths entryWidths)
open Common (Prog call sample each Two)
open Common.Threshold (onOracles)
open List (ofFn)
namespace Pl
variable {Γ : Family} {W : World Γ} (A : W.Agree)

theorem listed_facts (v : Fin 9 → F × F) (x : F) : (listed v x).length = 19 ∧ Pingo.pairs (listed v x) = v ∧ (listed v x)[18]! = x := by
  refine ⟨rfl, funext fun l => ?_, rfl⟩
  fin_cases l <;> rfl
theorem listed_of (a : Fin 19 → F) : ofFn a = listed (Pingo.pairs (ofFn a)) (a 18) := rfl
theorem widths_at (e : Entry) : (entryWidths Γ)[e.index]! = e.size + Γ.row.extra := by
  have := index_lt e
  rw [← size_at, entryWidths, getElem!_pos _ _ (by simp [sizes_length]; omega), getElem!_pos _ _ (by simp [sizes_length]; omega), List.getElem_map]
theorem widths_length : (entryWidths Γ).length = 311 := by simp [entryWidths, sizes_length]
theorem fits_order (x : Entry → ℤ) : (∀ i < (entryWidths Γ).length, Relation.Fits (entryWidths Γ)[i]! (order x)[i]!) ↔
    ∀ e, Relation.Fits (e.size + Γ.row.extra) (x e) := by
  refine ⟨fun h e => by simpa only [widths_at, order_get] using h e.index (widths_length ▸ index_lt e), fun h i hi => ?_⟩
  obtain ⟨e, rfl⟩ := index_onto i (widths_length ▸ hi)
  rw [widths_at, order_get]; exact h e
theorem leaf_part (x : Leaf → ℤ) (y : Later → ℤ) : (order (Sum.elim x y)).take 258 = (order (Sum.elim x 0)).take 258 := by
  refine List.ext_getElem (by simp [order_length]) fun i h1 h2 => ?_
  have hi : i < 258 := by simp at h1; omega
  obtain ⟨e, rfl⟩ := index_onto i (by omega)
  simp only [List.getElem_take]
  rw [← getElem!_pos (order _) _, ← getElem!_pos (order _) _, order_get, order_get]
  rcases e with e | e
  · rfl
  · exact absurd hi (not_lt.2 ((by decide +kernel : ∀ e : Later, 258 ≤ e.index) e))
theorem claim_eq (P s x w) : claim (Γ := Γ) P s x w = Folding.claimOf Γ.row P s x w := rfl
/-- The reading of a proof. -/
def readProof (K : Signer Γ) : P (Bytes × List Bytes × List ℤ × List F) := do
  pure (← take 32, ← many K.depth (take 64), ← signed (entryWidths Γ), ← many 19 element')
include A
theorem widths_pos : ∀ n ∈ entryWidths Γ, 1 ≤ n := fun n h => by
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 h; have := (facts A).2.2.2.2; omega
theorem fwd_proof {π : MProof} (h : W.Shaped π) : Fwd (readProof W.K)
    (ofFn π.salt, π.path.map ofFn, order (Sum.elim π.leaf π.later), listed π.pairs π.last) (World.putProof (Γ := Γ) π) := fun r => by
  have p := fwd_many (take 64) id (π.path.map ofFn) fun a ha => by obtain ⟨d, -, rfl⟩ := List.mem_map.1 ha; exact fwd_take (by simp)
  rw [List.length_map, h.1, ← depth_eq A, List.flatMap_map] at p
  have s := fwd_signed (widths_pos A) (by rw [order_length, widths_length]) ((fits_order (Sum.elim π.leaf π.later)).2 (Sum.rec h.2.1 h.2.2))
  have f := fwd_many element' putF (listed π.pairs π.last) fun a _ => fwd_element a
  simp only [World.putProof, List.append_assoc, readProof]
  rw [(fwd_take (n := 32) (by simp)).next]
  exact (p.next _ _).trans ((s.next _ _).trans (f.next _ _))
theorem proof_length {π : MProof} (h : W.Shaped π) : (World.putProof (Γ := Γ) π).length = W.K.proofLength := by
  simp [World.putProof, Signer.proofLength, List.length_flatMap, putF_length, (listed_facts ..).1, h.1, depth_eq A]; omega
theorem proof_ok {x q} (h : (readProof W.K x).run = some (.ok (q, []))) : ∃ π, W.Shaped π ∧ x = World.putProof (Γ := Γ) π := by
  obtain ⟨salt, _, h1, h⟩ := bind_ok h
  obtain ⟨path, _, h2, h⟩ := bind_ok h
  obtain ⟨v, _, h3, h⟩ := bind_ok h
  obtain ⟨f, _, h4, h⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := pure_ok h
  obtain ⟨l1, rfl⟩ := take_ok h1
  obtain ⟨p, rfl, l2, rfl⟩ := many_ok _ (·.length = 64) id (fun _ _ _ => take_ok) h2
  obtain ⟨⟨l3, c3⟩, rfl⟩ := signed_ok (widths_pos A) h3
  obtain ⟨a, rfl, -, rfl⟩ := many_ok _ (fun _ => True) putF (fun _ _ _ e => ⟨trivial, element_ok e⟩) h4
  have e : v = order (Sum.elim (fun e : Leaf => v[e.index]!) fun e : Later => v[e.index]!) :=
    order_ext _ _ (l3.trans widths_length) fun e => by cases e <;> rfl
  have c := (fits_order _).1 (e ▸ c3)
  have e2 : (ofFn fun i => id (p i)).flatten = (ofFn fun i => fix 64 (p i)).flatMap ofFn := by
    rw [List.flatMap_def, List.map_ofFn]; exact congrArg (fun f => (ofFn f).flatten) (funext fun i => (ofFn_fix _ _ (l2 i)).symm)
  have e4 : (ofFn fun i => putF (a i)).flatten = (listed (Pingo.pairs (ofFn a)) (a 18)).flatMap putF := by
    rw [← listed_of a, List.flatMap_def, List.map_ofFn]; rfl
  refine ⟨⟨fix 32 salt, ofFn fun i => fix 64 (p i), fun e => v[e.index]!, fun e => v[e.index]!, Pingo.pairs (ofFn a), a 18⟩,
    ⟨List.length_ofFn.trans (depth_eq A), fun e => c (.inl e), fun e => c (.inr e)⟩, ?_⟩
  rw [World.putProof, ← e, ofFn_fix _ _ l1, e2, e4, List.append_nil, List.append_assoc, List.append_assoc]

variable {v : Vault Γ} {x : Pool} {u : MPool Γ} {m : Place Γ → MRoots Γ} {tr : Dig} {b : Serial} (h : Ready W v x u m tr b)
include h
theorem kappa_sent (a : Slot Γ) : let p := Γ.seat W.K.j b a
    ∃ κ, (m p).kappa (turnOf W.K.j b) = some κ ∧ (∀ t, Relation.Fits (Relation.kappaSize + Γ.row.extra) (κ t)) ∧
      ((ofFn fun p => W.readRoots (m p))[p.val]!).1[b.val % Γ.turns]! = ofFn κ := by
  intro p
  have t := turnOf_val A b
  have lt : b.val % Γ.turns < min W.L.blocks.val Γ.turns := lt_min ((Nat.mod_le _ _).trans_lt h.lt) (Nat.mod_lt _ (turns_le A).1)
  obtain ⟨κ, e⟩ := Option.isSome_iff_exists.1 (((h.shaped p).1 (turnOf W.K.j b)).1.2
    ⟨⟨t ▸ (lt_min_iff.1 lt).2, t ▸ (lt_min_iff.1 lt).1⟩, by rw [t, active_mod]; exact ⟨a, rfl⟩⟩)
  refine ⟨κ, e, ((h.shaped p).1 _).2 κ e, ?_⟩
  have q : turnOf W.K.j (.ofNat _ (b.val % Γ.turns)) = turnOf W.K.j b := Fin.ext (by rw [turnOf_ofNat A _ (lt_min_iff.1 lt).2, t])
  rw [ofFn_bang, World.readRoots, getElem!_pos _ _ (by simpa using lt), List.getElem_map, List.getElem_range, World.kappaAt, q, e]; rfl
omit A in
theorem root_sent (a : Slot Γ) : let p := Γ.seat W.K.j b a
    ∃ g, (m p).root b = some g ∧ fix 64 ((ofFn fun p => W.readRoots (m p))[p.val]!).2[b.val]! = g := by
  intro p
  obtain ⟨g, e⟩ := Option.isSome_iff_exists.1 (((h.shaped p).2 b).2 ⟨h.lt, a, rfl⟩)
  refine ⟨g, e, ?_⟩
  rw [ofFn_bang, World.readRoots, getElem!_pos _ _ (by simpa using h.lt), List.getElem_map, List.getElem_range, Fin.ofNat_val_eq_self, e]
  exact fix_ofFn g

/-- The tests and the point for the proof of slot a. -/
theorem check_both (own : Option Proved) (ct : Dig) (k : Serial) (pick : Common.Seed) (o : Coin.Score) (a : Slot Γ) {π : MProof} (hπ : W.Shaped π)
    (ho : ∀ y ∈ own, W.O.twist (ofFn tr) b k (W.K.party W.K.j) = some y.twist ∧ W.O.void y.twist = false) :
    ∃ t d, Act' W b none (checked W.L W.K.j u m tr b k ct ⟨pick, Common.sampleInBall (W.oracle (.other (.fips (ofFn pick))))⟩ o (Γ.seat W.K.j b a) π) v t v ∧
      Can (W.table b none) (t.2.point W.L W.K.j) d ∧ ∀ s, ∀ r ∈ (W.K.check W.O x (ofFn tr) (ofFn fun p => W.readRoots (m p)) b own (ofFn ct) k
        (ofFn pick) o.val a (World.putProof (Γ := Γ) π) s).run, match r with | .ok q => t.1 ∧ q = (d, s) | .error _ => ¬ t.1 := by
  obtain ⟨κ, e1, f1, e2⟩ := kappa_sent A h a
  obtain ⟨g, e3, e4⟩ := root_sent h a
  set p := Γ.seat W.K.j b a with hp
  let c := Common.sampleInBall (W.oracle (.other (.fips (ofFn pick))))
  let n : Name Γ := ⟨u.pid, b, W.L.S p, ct, k, pick⟩
  let masked := order (Sum.elim π.leaf π.later)
  let nm := World.named u.pid b (W.L.S p)
  obtain ⟨cs, c1, c2⟩ := coins_both (W := W) ⟨n, o, π.leaf, π.later⟩ ⟨statement nm (ofFn ct) k (ofFn pick), o.val, masked⟩ rfl π.pairs π.last
  let w : Γ.tw.W := W.oracle (.other (.twist tr b k (W.L.S p)))
  let top := climbF nm (2 ^ W.L.depth + k) (fix 64 (W.point (.leaf u.pid b k (W.L.S p) π.salt π.leaf))) π.path
  have tk : π.path.take W.L.depth = π.path := List.take_of_length_le hπ.1.le
  let d := Folding.point 9 π.pairs cs.s π.last cs.γ
    (Pingo.levels fun m => Γ.places.point (without p (W.K.foldPieces (ofFn ct) k p (at19 m))) W.K.j)
    (claim (Γ := Γ) (publicOf c w o) (Relation.points Γ.places p (W.K.masks (ofFn u.pid) b (ofFn ct) k a) ⟨κ, π.leaf, π.later⟩ W.K.j)
      (Γ.places.point (without p (W.K.foldPieces (ofFn ct) k p (at19 none))) W.K.j) cs.w)
  let T : Prop := (⟨κ, π.leaf, π.later⟩ : Relation.Sent).Lengths Γ.row ∧ π.path.length = W.L.depth ∧ some g = some top ∧ ¬ Γ.tw.void w
  refine ⟨(T, ⟨n, publicOf c w o, p, κ, π, cs⟩), d, (does_dig _).seq ((does_climb _ _ _ _ _ _).seq ((does_hash _).seq ((does_oracles c1).seq
    ((Does.ret _ _).to (by simp only [e1, e3, tk, Option.getD_some, T, top, w, n, c, nm]))))), (can_masks A u.pid ct b k pick a).seq ((can_folds A u.pid ct b k pick p).seq (Can.ret _)),
    fun s r hr => ?_⟩
  have en : input x.pid [b.val, W.K.party p] = nm := by rw [h.pid, party_eq A]; rfl
  have et : (climb (Pingo.nodeOf nm) (2 ^ W.K.depth + k.val) (fix 64 (leafName nm k (ofFn π.salt) (masked.take 258)))
      ((π.path.map ofFn).map (fix 64)) = pure g) ↔ g = top := by
    rw [climb_pure, List.map_map, show fix 64 ∘ ofFn = (id : Dig → Dig) from funext fix_ofFn, List.map_id, depth_eq A, leaf_part]
    show (Prog.ret top : Prog Empty (fun _ => Unit) Dig) = Prog.ret g ↔ _
    exact ⟨fun e => (Prog.ret.inj e).symm, fun e => congrArg _ e.symm⟩
  unfold Signer.check at hr
  replace hr := ((fwd_within (fwd_proof A hπ)).next _ s).symm.trans hr
  simp only [← hp, en, e4, e2] at hr
  dsimp only
  by_cases c3 : g = top
  swap
  · rw [need_no (fun e => c3 (et.1 e))] at hr
    obtain rfl := Option.some.inj hr
    exact fun e => c3 (Option.some.inj e.2.2.1)
  rw [need_yes (et.2 c3)] at hr
  have last (z : latent.Twist) (hz : W.O.twist (ofFn tr) b k (W.K.party p) = some z) (hv : W.O.void z = false) :
      T ∧ checkPoint Γ.row (Signer.publicOf W.O (Common.sampleInBall fun i => Fips204.real.H (ofFn pick) i.val) z o.val) (statement nm (ofFn ct) k (ofFn pick))
        (Relation.points Γ.places p (W.K.masks x.pid b (ofFn ct) k a) ⟨fun t => (ofFn κ)[t.val]!, fun e => masked[e.index]!, fun e => masked[e.index]!⟩ W.K.j)
        masked (listed π.pairs π.last) ((List.range 19).map fun i => Γ.places.point (without p (W.K.foldPieces (ofFn ct) k p i)) W.K.j) = d := by
    have ew : w = W.toW z := by simp only [w, World.oracle, ← party_eq A, hz, Option.elim]
    have eP : Signer.publicOf W.O (Common.sampleInBall fun i => Fips204.real.H (ofFn pick) i.val) z o.val = publicOf c w o := by
      show Signer.publicOf W.O c z o.val = _
      rw [ew, Signer.publicOf, publicOf, (A.twist _ _ _ _ z hz).1, (A.twist _ _ _ _ z hz).2.1, ZMod.natCast_zmod_val]
    refine ⟨⟨⟨f1, hπ.2.1, hπ.2.2⟩, hπ.1, by rw [c3], by rw [ew, (A.twist _ _ _ _ z hz).2.2, hv]; simp⟩, ?_⟩
    have es : (⟨fun t => (ofFn κ)[t.val]!, fun e => masked[e.index]!, fun e => masked[e.index]!⟩ : Relation.Sent) = ⟨κ, π.leaf, π.later⟩ :=
      Relation.Sent.ext (funext (ofFn_bang κ)) (funext fun e => order_get _ (.inl e)) (funext fun e => order_get _ (.inr e))
    have lv := levels_list fun i => Γ.places.point (without p (W.K.foldPieces (ofFn ct) k p i)) W.K.j
    simp only [d]
    rw [eP, es, h.pid, lv.1, checkPoint, (listed_facts ..).2.1, (listed_facts ..).2.2, lv.2]
    simp only [show (publicOf c w o).sent = o from rfl, c2, claim_eq, show at19 none = 18 from rfl]
  generalize eo : (if p = W.K.j then own else none) = mine at hr
  rcases mine with _ | y
  · rcases ez : W.O.twist (ofFn tr) b k (W.K.party p) with _ | z <;> simp only [ez] at hr
    · exact absurd (hr.symm.trans (ends_none _ s)) (Option.some_ne_none r)
    · rw [ends_next] at hr
      by_cases cv : W.O.void z = false
      · rw [need_yes cv, pure_bind, run_pure, (last z ez cv).2] at hr
        obtain rfl := Option.some.inj hr
        exact ⟨(last z ez cv).1, rfl⟩
      · rw [need_no cv] at hr
        obtain rfl := Option.some.inj hr
        refine fun e => e.2.2.2 ?_
        simp only [w, World.oracle, ← party_eq A, ez, Option.elim, (A.twist _ _ _ _ z ez).2.2]; simpa using cv
  · have pj : p = W.K.j ∧ own = some y := by
      by_cases q : p = W.K.j
      · exact ⟨q, by rwa [if_pos q] at eo⟩
      · rw [if_neg q] at eo; cases eo
    obtain ⟨o1, o2⟩ := ho y pj.2
    simp only [] at hr
    rw [pure_bind, run_pure, (last _ (pj.1 ▸ o1) o2).2] at hr
    obtain rfl := Option.some.inj hr
    exact ⟨(last _ (pj.1 ▸ o1) o2).1, rfl⟩
end Pl

end Refine.Pingo
