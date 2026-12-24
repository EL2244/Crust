import Refine.Frazil.Proof.Honest.Numbers
import Refine.Frazil.Proof.Garble.Pure.Rows
import Refine.Frazil.Proof.Garble.Pure.Seeds
import Refine.Frazil.Proof.Garble.Pure.Walk
/-! # Two rounds: rows, seeds and the walk -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open frazil.profile (Profile)
open seed_engine.keys (Keys)
open Common (Bytes)

variable {all : Keys} {k : ℕ → Keys} {p : Profile}
theorem Dealt.layer_symm (h : Dealt all k) (kid : Bytes) {j l : ℕ} (hj : j < all.terms.n.val) (hl : l < all.terms.n.val) :
    (layerKeys (k j) kid)[l]! = (layerKeys (k l) kid)[j]! := by
  obtain ⟨f1, t1, n1, m1, -⟩ := h.held j hj
  obtain ⟨f2, t2, n2, m2, -⟩ := h.held l hl
  have p := h.pairs j hj l hl
  by_cases c : j = l
  · rw [c]
  simp only [layerKeys, t1, t2, m1, m2, tape_plain f1.plain, tape_plain f2.plain, padTape, n1, n2, p, pairTape, hj, hl, List.length_map, List.length_range, getElem!_pos,
    List.getElem_map, List.getElem_range, if_neg c, if_neg (Ne.symm c), min_comm j l, max_comm j l]
theorem Dealt.sharesK (h : Dealt all k) (hp : Tabled p) (ht : Serves all.terms p) (aes rid block owner) {slot : ℕ} (hs : slot < p.slots.val) :
    Shares (pointE (deg p)) (slotK p slot) p.f.val (everyone p) (fun j => (ofBatch aes (k j) rid).pointK block slot owner)
      ((ofBatch aes all rid).ownK block owner) := by
  have en : all.terms.n.val = p.n.val := by rw [ht.1]
  have := form_shares aes (digest "frazil/pieces" rid) (kAt aes all.terms.long block) owner h (en ▸ apartE hp hs)
  rw [ht.2.1, en] at this
  refine this.congr (fun j hj => ?_) (by rw [Source.ownK, pieceK_eq, ofBatch])
  rw [Source.pointK, Source.overK, unsigned (h.held j (en ▸ members_all hj)).1, pieceK_eq, Source.deg, ofBatch]
  simp only [(h.held j (en ▸ members_all hj)).2.1, ht.deg, ht.slot]
theorem Dealt.ownK (h : Dealt all k) (aes rid block) {l : ℕ} (hl : l < all.terms.n.val) :
    (ofBatch aes (k l) rid).ownK block (2 ^ l) = (ofBatch aes all rid).ownK block (2 ^ l) := by
  rw [Source.ownK, Source.ownK, pieceK_eq, pieceK_eq, ofBatch, ofBatch]
  simp only [(h.held l hl).2.1]
  exact total_own aes _ (kAt aes all.terms.long block) h hl
theorem fold_flat (u : ℕ → ℕ → K) (l : List ℕ) : ∀ G : List ℕ,
    (l.map fun j => G.flatMap fun g => kBytes (u j g)).foldl xorBytes (List.replicate (32 * G.length) 0) = G.flatMap fun g => kBytes (l.map (u · g)).sum
  | [] => by induction l <;> simp_all [xorBytes]
  | g :: G => by
    simp only [List.flatMap_cons, List.length_cons]
    rw [Nat.mul_succ, Nat.add_comm, List.replicate_add, fold_append (n := 32) _ _ l _ _ (by simp) (by simp), fold_flat u l G, zeros_eq,
      fold_kBytes, zero_add]
theorem sub_all (h : Tabled p) {U : ℕ} (hU : U < 2 ^ p.n.val) : members U ⊆ members (everyone p) := fun j hj => by
  have := member_lt hU hj; have := h.sizes
  rw [mem_members, everyone, Nat.testBit_two_pow_sub_one]; simp; omega

theorem walks_holds : Walks := by
  refine ⟨fun all k kid h j hj l hl => h.layer_symm kid hj hl, ?_⟩
  intro aes g all k rid γ τ a x parts L β p G h3 ht hd eL hx hβ
  have hp := h3.1
  have h2 : InTwo p := ⟨hp.served, h3.2⟩
  have en : all.terms.n.val = p.n.val := by rw [ht.1]
  have sz := hp.sizes
  have hG : G.length = p.f.val + 1 := (length_garblers hp.toLoose τ a).1
  have hR : (members (rowPanel p τ a)).card = 2 * p.f.val + 1 := by rw [← rising_length, (length_garblers hp.toLoose τ a).2]
  have e8 := hp.late
  have gl : ∀ l ∈ G, l < p.n.val := fun l hl => rising_lt (garblers_lt hp.toLoose _ _) hl
  have hs : a % p.slots.val < p.slots.val := Nat.mod_lt _ (by omega)
  let nm := attemptName (bytes g.kid.val) (γ, a)
  have base : ∀ j < p.n.val, (x j).p = p ∧ (x j).me = j ∧ (x j).nm a = nm ∧ (x j).made.order.turn.val = τ ∧ (x j).sent a = parts[j]? ∧
      ∀ l < p.n.val, (x j).layer[l]! = (x l).layer[j]! := fun j hj => by
    obtain ⟨a1, a2, a3, -, a5, a6, -, -, a9⟩ := hx j hj
    exact ⟨by rw [Garbling.p, a1], a2, by rw [Garbling.nm, a1, a5], a6, a9,
      fun l hl => by rw [a3, (hx l hl).2.2.1]; exact hd.layer_symm _ (en ▸ hj) (en ▸ hl)⟩
  have rows : ∀ i < cells p, (rising (rowPanel p τ a)).foldl (init := List.replicate (32 * (p.f.val + 1)) 0)
      (fun r j => xorBytes r (chunk (32 * (p.f.val + 1)) ((x j).terms a) i)) = G.flatMap fun l => (x l).seed a (β i).toNat := fun i hi => by
    let bit j := inE (deg p) (((x j).made.kits.val[a]?.map (nats ·.bits.val)).getD [])[i]!
    let y j b l := (ofBatch aes (k j) rid).pointK b (a % p.slots.val) (2 ^ l)
    let u j l := weight (pointE (deg p)) (slotK p (a % p.slots.val)) (rowPanel p τ a) j * (y j (seedAt a l) l + bit j * y j (seedAt a l + 2) l)
    have e : (rising (rowPanel p τ a)).map (fun j => chunk (32 * (p.f.val + 1)) ((x j).terms a) i) =
        (rising (rowPanel p τ a)).map fun j => G.flatMap fun l => kBytes (u j l) := List.map_congr_left fun j hj => by
      have hj := rising_lt (rowPanel_lt hp.toLoose _ _) hj
      obtain ⟨a1, a2, -, a4, -, a6, fit, ha, -⟩ := hx j hj
      have ep := (base j hj).1
      have hk : a < (x j).made.kits.val.length := by rw [fit.kits.1, madeKits, if_neg h2.2]; exact ha
      have lb : (((x j).made.kits.val[a]?.map (nats ·.bits.val)).getD []).length = cells p := by
        rw [List.getElem?_eq_getElem hk]; simpa [nats] using (fit.kits.2 a hk).1.bits.1
      have := chunk_flatMap (n := 32 * (p.f.val + 1)) (fun bit => G.flatMap fun l => kBytes (weight (pointE (deg p)) (slotK p (a % p.slots.val))
        (rowPanel p τ a) j * (y j (seedAt a l) l + inE (deg p) bit * y j (seedAt a l + 2) l))) [] _ i (lb ▸ hi)
        fun _ _ => by simp [List.length_flatMap, hG, Nat.mul_comm]
      rw [List.append_nil, ← getElem!_pos _ i (lb ▸ hi)] at this
      rw [← this, Garbling.terms, Garbling.garblers, Garbling.panel, ep, a2, a4, a6]
    rw [← List.foldl_map, e, ← hG, fold_flat]
    refine List.flatMap_congr fun l hl => ?_
    obtain ⟨-, a2, -, a4, -⟩ := hx l (gl l hl)
    rw [Garbling.seed, a2, a4, hd.ownK _ _ _ (en ▸ gl l hl), hd.ownK _ _ _ (en ▸ gl l hl), sum_rising]
    exact congrArg _ (((((hd.sharesK hp ht aes rid (seedAt a l) (2 ^ l) hs).mono (Nat.le_add_left _ _)).add
      ((hβ i hi).mul (hd.sharesK hp ht aes rid (seedAt a l + 2) (2 ^ l) hs))).subset (sub_all hp (rowPanel_lt hp.toLoose _ _))).interp (apartE hp hs)
      (rowPanel_lt hp.toLoose _ _) (by rw [hR]; omega))
  refine ⟨rows, fun terms v => ?_⟩
  intro b es
  have hc : arcOf p (endOf p v) < cells p := Nat.mod_lt _ (by rcases cells_mem p with c | c | c <;> omega)
  have eL' := eL
  unfold keepParts at eL'
  dsimp only at eL'
  split_ifs at eL' with lens
  have g1 : L.garblers = garblers p τ a := by cases eL'; rfl
  have g2 : L.garbled = G.map (parts[·]!.take (garbledBytes p)) := by cases eL'; rfl
  let key l : Bytes := ((((x l).ownTables a).map (·.2)).getD [])[arcOf p (endOf p v)]!
  have each : ∀ r (hr : r < G.length), (∃ T ∈ (x G[r]).ownTables a, T.2[arcOf p (endOf p v)]? = some (key G[r])) ∧
      walkTo p nm G[r] L.garbled[r]! v ((((List.range (5 * (p.f.val + 1))).map fun n => let y := (x G[n / 5]!).made
        primeLabel p ((y.nonces.val[a]?.map (nats ·.own.val)).getD []) (nats y.own_step.val) (n % 5) v).drop (5 * r)).take 5) =
        some (some (key G[r])) := fun r hr => by
    have hl := gl _ (List.getElem_mem hr)
    obtain ⟨b1, b2, b3, b4, b5, -⟩ := base _ hl
    have gb : ((x G[r]).garblers a).testBit (x G[r]).me := by
      rw [Garbling.garblers, b1, b2, b4]; exact (mem_rising.1 (List.getElem_mem hr)).2
    rw [List.getElem?_eq_getElem (lens.1 ▸ hl), Garbling.sent, if_pos gb, Option.map_eq_some_iff] at b5
    obtain ⟨⟨T, keys⟩, eT, ey⟩ := b5
    have eT' := eT
    rw [Garbling.ownTables, b1, b2, b3] at eT'
    have lk : keys.length = cells p := by
      unfold tables at eT'
      obtain ⟨_, -, eT'⟩ := Option.bind_eq_some_iff.1 eT'
      obtain ⟨_, -, eT'⟩ := Option.bind_eq_some_iff.1 eT'
      rw [← (Prod.mk.inj (Option.some.inj eT')).2]; simp
    have ek : keys[arcOf p (endOf p v)]? = some (key G[r]) := by
      simp only [key, eT, Option.map_some, Option.getD_some]
      rw [getElem!_pos _ _ (lk ▸ hc), List.getElem?_eq_getElem]
    refine ⟨⟨_, eT, ek⟩, ?_⟩
    obtain ⟨lt, -⟩ := walkFinds_holds p h2 _ _ _ _ _ _ _ [] v eT'
    obtain ⟨rest, er⟩ : ∃ rest, L.garbled[r]! = T ++ rest := by
      rw [g2, getElem!_pos _ r (by simpa using hr), List.getElem_map, getElem!_pos parts _ (lens.1 ▸ hl), ← ey]
      simp only [List.append_assoc]
      exact ⟨_, by rw [List.take_append, List.take_of_length_le (by rw [lt, garbledBytes]; omega)]⟩
    rw [er, ← ek, ← (walkFinds_holds p h2 _ _ _ _ _ _ _ rest v eT').2]
    congr 1
    refine List.ext_getElem (by simp; omega) fun t h1 h3 => ?_
    have h3 : t < 5 := by simpa using h3
    simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
    rw [show (5 * r + t) / 5 = r by omega, show (5 * r + t) % 5 = t by omega, getElem!_pos G r hr]
  have em := mapM_map (fun y : ℕ × ℕ => walkTo p nm y.1 L.garbled[y.2]! v ((((List.range (5 * (p.f.val + 1))).map fun n =>
      let y := (x G[n / 5]!).made
      primeLabel p ((y.nonces.val[a]?.map (nats ·.own.val)).getD []) (nats y.own_step.val) (n % 5) v).drop (5 * y.2)).take 5))
    (fun y => some (key y.1)) (l := G.zipIdx) fun y hy => by
      obtain ⟨c1, c2⟩ := List.mem_zipIdx' hy
      rw [c2]; exact (each y.2 c1).2
  have e2 : (G.zipIdx.map fun y => some (key y.1)).mapM id = some (G.map key) := by
    rw [mapM_of_map id (fun y : ℕ × ℕ => some (key y.1)) (fun y => key y.1) fun _ _ => rfl]
    exact congrArg _ (by rw [show (fun y : ℕ × ℕ => key y.1) = key ∘ Prod.fst from rfl, ← List.map_map, List.zipIdx_map_fst])
  have un := rowsOpen_holds p h2 x parts (G.map key) τ a nm L _ hc (fun j hj => by
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := base j hj
    exact ⟨b1, b2, b3, b4, b5, b6, (hx j hj).2.2.2.2.2.2.1, (hx j hj).2.2.2.2.2.2.2.1⟩) eL (by
      rw [g1, List.forall₂_map_right_iff, List.forall₂_same]
      intro l hl
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
      exact (each r hr).1)
  rw [e8, rows _ hc] at un
  have so := seedsOpen_holds p h2 x parts τ a nm L b.toNat (Bool.toNat_lt b) base eL
  refine ⟨(keysOf p nm L (uncovered nm L (arcOf p (endOf p v)) (G.map key)) 0, keysOf p nm L (uncovered nm L (arcOf p (endOf p v)) (G.map key)) 1),
    ?_, ?_⟩
  · unfold openKeys
    simp only [show sumTerms g.profile terms = _ from es, Option.elim_some, g1]
    rw [show List.mapM _ _ = _ from em]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    rw [e2]; rfl
  · rw [un, ← so, g1]
    cases hb : b <;> simp only [b] at hb <;> simp [hb, G]

end Refine.Frazil.Honest
