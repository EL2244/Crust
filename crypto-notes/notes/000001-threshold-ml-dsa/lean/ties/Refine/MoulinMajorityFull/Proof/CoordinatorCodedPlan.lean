import Refine.MoulinMajorityFull.Proof.CoordinatorCode
import Refine.MoulinMajorityFull.Proof.CoordinatorLifeNote
import Refine.MoulinMajorityFull.Proof.PlanWitness
open Common Refine.MoulinMajorityFull.Plan MoulinMajority
open _root_.Rust
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Cd
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full
open Refine.MoulinMajorityFull.Plan (Sound pairsOf)
variable {G : Setup} {ρ n t K : ℕ} {σ : ℕ → Party G}

theorem committee_at {k : Kit G} (ok : k.Ok) (j₀ : Party G) (ne : (G.members ρ).Nonempty) : Committee G ρ #(G.members ρ) (G.threshold ρ) (partyAtPoint j₀ ρ) := by
  have inj := (ok.1.2 ρ).1.injOn
  have im : (G.members ρ).image G.point = Icc 1 #(G.members ρ) := eq_of_subset_of_card_le (fun x hx => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
      have := ok.2.1 j; rw [(mem_filter.1 hj).2] at this
      exact mem_Icc.2 ⟨(ok.1.1 j).1, this⟩) (by rw [card_image_of_injOn inj]; simp)
  have at' (s) (hs : s ∈ Icc 1 #(G.members ρ)) : partyAtPoint j₀ ρ s ∈ G.members ρ ∧ G.point (partyAtPoint j₀ ρ s) = s := by
    obtain ⟨j, hj, e⟩ := mem_image.1 (im ▸ hs)
    obtain ⟨a, ha⟩ := min_of_mem (mem_filter.2 ⟨hj, e⟩ : j ∈ (G.members ρ).filter (G.point · = s))
    rw [partyAtPoint, ha]; exact mem_filter.1 (mem_of_min ha)
  refine ⟨ok.1, Subset.antisymm (fun i hi => ?_) (image_subset_iff.2 fun s hs => (at' s hs).1), fun s hs => (at' s hs).2, rfl, ne.card_pos⟩
  have hp : G.point i ∈ Icc 1 #(G.members ρ) := im ▸ mem_image_of_mem _ hi
  exact mem_image.2 ⟨_, hp, inj (at' _ hp).1 hi (at' _ hp).2⟩
theorem points_parties (R : Committee G ρ n t σ) {l : List U8} (h : Plan.Indexed n l) : (Plan.partiesOf σ l).map G.point = nats l := by
  simp only [Plan.partiesOf, nats, List.map_map]
  exact List.map_congr_left fun s m => R.point _ (mem_Icc.2 (h s m))
theorem paired (R : Committee G ρ n t σ) {P} (h : Sound n t K P) (A) : Life.Paired (selector σ P A) := fun e m => by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 m
  obtain ⟨a, b, c⟩ := h.pairs.1 p hp
  exact card_pair fun e => by have := R.injOn (by simp; omega) (by simp; omega) e; omega

theorem usizeOf_spec {x : ℕ} (h : x ≤ 2 ^ 16) : usizeOf x ⦃ r => r.val = x ⦄ := by
  have : x ≤ Usize.max := by scalar_tac
  rw [usizeOf, if_pos this]; exact (spec_ok _).2 (usize_mk_val _ this)
theorem partiesOf_spec {l : List ℕ} (h : ∀ x ∈ l, x < 256) (few : l.length ≤ 2 ^ 16) : partiesOf l ⦃ r => nats r.val = l ⦄ := by
  rw [partiesOf, if_pos h]
  refine spec_mono (vec_spec _ (by simp; scalar_tac)) fun r e => ?_
  have := congrArg (List.map Fin.val) e
  simp only [bytes, List.map_map] at this
  exact this.trans ((List.map_congr_left fun x m => Nat.mod_eq_of_lt (h x m)).trans (List.map_id _))
theorem exists_words (ty : UScalarTy) {l : List ℕ} (few : l.length ≤ 2 ^ 16) (h : ∀ x ∈ l, x < 2 ^ ty.numBits) :
    ∃ v : alloc.vec.Vec (UScalar ty), nats v.val = l := by
  obtain ⟨v, -, e⟩ := spec_imp_exists (words_spec ty l (by scalar_tac) h); exact ⟨v, e⟩
theorem exists_vec {α β : Type} (f : α → β) {l : List β} (few : l.length ≤ 2 ^ 16) (h : ∀ b ∈ l, ∃ a, f a = b) :
    ∃ v : alloc.vec.Vec α, v.val.map f = l := by
  have : ∃ u : List α, u.map f = l := by
    clear few
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons b l ih =>
      obtain ⟨a, rfl⟩ := h b (by simp); obtain ⟨u, rfl⟩ := ih fun b m => h b (by simp [m]); exact ⟨a :: u, rfl⟩
  obtain ⟨u, rfl⟩ := this
  exact ⟨.from u (by simp at few; scalar_tac), by simp⟩
theorem exists_finding {y : Told} {x u : List ℕ} {f : ℕ} (h : y.Fine x f u) (pre : u <+: x) (hx : ∀ a ∈ x, a ≤ 128) (few : x.length ≤ 128) (hf : f ≤ 128) :
    ∃ z, toldOf z = y := by
  have u8 {a} (m : a ∈ x) : ∃ b : U8, b.val = a := ⟨⟨BitVec.ofNat _ a⟩, Nat.mod_eq_of_lt (by have := hx a m; show a < 2 ^ 8; omega)⟩
  obtain ⟨a, ea⟩ := exists_words .U8 h.short.1 fun a m => by have := hx a (h.names m); show a < 2 ^ 8; omega
  obtain ⟨b, eb⟩ := exists_vec (fun e : U8 × U8 => (e.1.val, e.2.val)) h.short.2 fun e m => by
    obtain ⟨p, ep⟩ := u8 (h.pairs e m).1; obtain ⟨q, eq⟩ := u8 (h.pairs e m).2.1; exact ⟨(p, q), Prod.ext ep eq⟩
  obtain ⟨c, ec⟩ := exists_words .U8 (((h.silent.2.subperm h.silent.1).length_le.trans few).trans (by norm_num))
    fun a m => by have := hx a (h.silent.1 m); show a < 2 ^ 8; omega
  obtain ⟨names, pairs, silent, misfit⟩ := y
  rcases misfit with _ | ⟨seats, degree, cols⟩
  · exact ⟨⟨a, b, c, none⟩, by simp only [toldOf, ea, eb, ec, Option.map_none]⟩
  obtain ⟨rfl, rfl, l, w⟩ := h.misfit _ rfl
  replace hx := fun a m => hx a (pre.subset m)
  replace few := pre.length_le.trans few
  dsimp only at few hf l w hx
  obtain ⟨s, es⟩ := exists_words .U8 (l := seats) (by omega) fun a m => by have := hx a m; show a < 2 ^ 8; omega
  obtain ⟨d, -, ed⟩ := spec_imp_exists (usizeOf_spec (x := degree) (by omega))
  obtain ⟨v, ev⟩ := exists_vec columnOf l fun ⟨q', c⟩ m => by
    obtain ⟨len, small⟩ := w _ m
    cases q'
    · obtain ⟨u, eu⟩ := exists_words .U64 (l := c) (by dsimp only at len; omega) fun a m => (small a m).trans (show modulus false < 2 ^ 64 by decide)
      exact ⟨.P u, by rw [columnOf, eu]⟩
    · obtain ⟨u, eu⟩ := exists_words .U32 (l := c) (by dsimp only at len; omega) fun a m => (small a m).trans (show modulus true < 2 ^ 32 by decide)
      exact ⟨.Q u, by rw [columnOf, eu]⟩
  exact ⟨⟨a, b, c, some ⟨s, d, v⟩⟩, by simp only [toldOf, ea, eb, ec, Option.map_some, es, ed, ev]⟩

theorem nats_inj {a b : List U8} (h : nats a = nats b) : a = b :=
  List.map_injective_iff.2 (fun _ _ e => UScalar.eq_of_val_eq e) h
theorem idxOf_map {α β : Type} [DecidableEq α] [DecidableEq β] {f : α → β} {j : α} : ∀ {l : List α}, (∀ a ∈ l, f a = f j → a = j) →
    (l.map f).idxOf (f j) = l.idxOf j
  | [], _ => rfl
  | a :: l, h => by
    by_cases e : a = j
    · simp [e]
    · rw [List.map_cons, List.idxOf_cons_ne _ e, List.idxOf_cons_ne _ fun u => e (h a (by simp) u), idxOf_map fun b m => h b (by simp [m])]
theorem map_inj_on {α β : Type} {f : α → β} : ∀ {l l' : List α}, (∀ a ∈ l, ∀ b ∈ l', f a = f b → a = b) → l.map f = l'.map f → l = l'
  | [], [], _, _ => rfl
  | a :: l, b :: l', h, e => by
    rw [h a (by simp) b (by simp) (List.cons.inj e).1, map_inj_on (fun a m b m' => h a (by simp [m]) b (by simp [m'])) (List.cons.inj e).2]
theorem note_code (R : Committee G ρ n t σ) {P} (h : Sound n t K P) {S W : List U8} (hS : Plan.Indexed n S) (up : (Plan.partiesOf σ S).Pairwise (· < ·))
    (pre : W <+: S) (clear : ∀ s ∈ W, s ∉ P.suspects.val) {y : Told} (A)
    (fine : y.Fine ((Plan.partiesOf σ S).map G.point) (G.f ρ) ((Plan.partiesOf σ W).map G.point)) :
    (do let f ← findingOf y; plan.Plan.note P f) ⦃ P' => Sound n t K P' ∧
      selector σ P' A = (selector σ P A).note ρ (Plan.partiesOf σ W) (y.found (Plan.partiesOf σ S)) ⦄ := by
  have hW : Plan.Indexed n W := fun s m => hS s (pre.subset m)
  rw [points_parties R hS, points_parties R hW] at fine
  have mem {a : U8} : a.val ∈ nats S ↔ a ∈ S := ⟨fun m => by obtain ⟨b, u, e⟩ := List.mem_map.1 m; exact UScalar.eq_of_val_eq e ▸ u,
    List.mem_map_of_mem⟩
  have rise : (nats S).Pairwise (· < ·) := by
    rw [← points_parties R hS, List.pairwise_map]
    exact up.imp_of_mem fun {a b} u w lt => (R.ok.2 ρ).1 (by obtain ⟨s, m, rfl⟩ := List.mem_map.1 u; exact R.at_home (mem_Icc.2 (hS s m)))
      (by obtain ⟨s, m, rfl⟩ := List.mem_map.1 w; exact R.at_home (mem_Icc.2 (hS s m))) lt
  have few : (nats S).length ≤ 128 := by
    have := (List.toFinset_card_of_nodup (rise.imp ne_of_lt)).symm.trans_le (card_le_card (t := Icc 1 n) fun x m => by
      obtain ⟨s, u, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 m); exact mem_Icc.2 (hS s u))
    have := R.sizes.1; simp at *; omega
  have ex := exists_finding fine (pre.map _) (fun a m => by obtain ⟨s, u, rfl⟩ := List.mem_map.1 m; exact (hS s u).2.trans R.sizes.1) few R.sizes.2
  rw [findingOf, dif_pos ex, bind_tc_ok]
  generalize ex.choose = f, ex.choose_spec = ef
  subst ef
  have sub {l : List U8} (u : nats l ⊆ nats S) : l ⊆ S := fun a m => mem.1 (u (List.mem_map_of_mem m))
  have st := Plan.stands_found R (S := W) (y := f) (fun s m => hS s (sub fine.names m))
    (fun p m => by
      obtain ⟨a, b, c⟩ := fine.pairs _ (List.mem_map_of_mem m)
      exact ⟨mem_Icc.2 (hS _ (mem.1 a)), mem_Icc.2 (hS _ (mem.1 b)), fun e => c (congrArg UScalar.val e)⟩)
    ⟨fun s m => hS s (sub fine.silent.1 m), List.Nodup.of_map _ fine.silent.2⟩
    (fun m e => by
      obtain ⟨a, b, -, c⟩ := fine.misfit _ (Option.mem_map_of_mem _ e)
      obtain rfl : m.parties.val = W := nats_inj a
      refine ⟨rfl, ⟨List.pairwise_cons.2 ⟨fun x u => ?_, rise.sublist (pre.map _).sublist⟩, hW, b, fun v u => ?_⟩⟩
      · obtain ⟨s, w, rfl⟩ := List.mem_map.1 u; exact (hW s w).1
      · obtain ⟨l, w⟩ := c _ (List.mem_map_of_mem u)
        cases v <;> exact ⟨by simpa [columnOf] using l, fun x u => w _ (List.mem_map_of_mem u)⟩)
  refine spec_mono (Plan.plan_meets.note G ρ n t σ K P A W f _ R h hW clear st) fun P' ⟨a, b, _⟩ => ⟨a, b.trans ?_⟩
  have pt {s : U8} (m : s ∈ S) : G.point (σ s.val) = s.val := R.point _ (mem_Icc.2 (hS s m))
  have find {s : U8} (m : s ∈ S) {j} (u : j ∈ Plan.partiesOf σ S) : G.point j = s.val ↔ j = σ s.val := by
    obtain ⟨b, w, rfl⟩ := List.mem_map.1 u
    rw [pt w]; exact ⟨fun e => by rw [e], fun e => by rw [← pt w, e, pt m]⟩
  have home {j} (u : j ∈ Plan.partiesOf σ S) : j ∈ G.members ρ := by
    obtain ⟨s, m, rfl⟩ := List.mem_map.1 u; exact R.at_home (mem_Icc.2 (hS s m))
  refine Life.note_same ?_ ?_ ?_ ?_
  · ext j
    simp only [Told.found, toldOf, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    refine ⟨fun u => ?_, fun ⟨u, w⟩ => ?_⟩
    · obtain ⟨s, m, rfl⟩ := List.mem_map.1 u
      exact ⟨List.mem_map_of_mem (sub fine.names m), decide_eq_true (by rw [pt (sub fine.names m)]; exact List.mem_map_of_mem m)⟩
    · obtain ⟨s, m, e⟩ := List.mem_map.1 (of_decide_eq_true w)
      exact (find (sub fine.names m) u).1 e.symm ▸ List.mem_map_of_mem m
  · simp only [Told.found, toldOf, pairsOf, List.map_map]
    refine List.map_congr_left fun p m => ?_
    obtain ⟨a, b, -⟩ := fine.pairs _ (List.mem_map_of_mem m)
    ext j
    simp only [Function.comp, mem_insert, mem_singleton, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    refine ⟨fun u => ?_, fun ⟨u, w⟩ => by rwa [find (mem.1 a) u, find (mem.1 b) u] at w⟩
    rcases u with rfl | rfl
    exacts [⟨List.mem_map_of_mem (mem.1 a), .inl (pt (mem.1 a))⟩, ⟨List.mem_map_of_mem (mem.1 b), .inr (pt (mem.1 b))⟩]
  · simp only [Told.found, toldOf, nats, List.filterMap_map]
    refine (congrFun (List.filterMap_eq_map (f := fun s : U8 => σ s.val)) f.silent.val).symm.trans (List.filterMap_congr fun s m => ?_)
    have u := sub fine.silent.1 m
    obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨σ s.val, List.mem_map_of_mem u, by simp [pt u]⟩ :
      ((Plan.partiesOf σ S).find? (G.point · = s.val)).isSome)
    exact ((find u (List.mem_of_find?_eq_some e)).1 (by simpa using List.find?_some e) ▸ e).symm
  · simp only [Told.found, toldOf, Option.map_map]
    cases e : f.misfit with
    | none => exact .none
    | some m =>
      obtain ⟨a, -⟩ := fine.misfit _ (Option.mem_map_of_mem _ e)
      obtain rfl : m.parties.val = W := nats_inj a
      have sub' : Plan.partiesOf σ m.parties.val <+: Plan.partiesOf σ S := pre.map _
      have same (j) (u : j ∈ Plan.partiesOf σ m.parties.val) (k) : sharesOf m j k = (m.values.val.map columnOf)[k]?.elim (0 : Twin) fun c =>
          let v := c.2.getD ((Plan.partiesOf σ S).idxOf j) 0; if c.1 then (0, (v : Fq)) else ((v : Moulin.Fp), 0) := by
        have ix : (nats m.parties.val).idxOf (G.point j) = (Plan.partiesOf σ S).idxOf j := by
          obtain ⟨r, er⟩ := sub'
          rw [← points_parties R hW, ← er, List.idxOf_append_of_mem u]
          exact idxOf_map fun a w e => (R.ok.2 ρ).1.injOn (home (er ▸ List.mem_append_left _ w)) (home (er ▸ List.mem_append_left _ u)) e
        unfold sharesOf; rw [List.getElem?_map]
        rcases m.values.val[k]? with _ | _ | _ <;> first | rfl | (simp only [Option.elim_some, Option.map_some, shareAt, columnOf, ← ix]; rfl)
      refine .some ⟨List.range m.values.val.length, List.pairwise_lt_range, fun k u => List.mem_range.2 (not_le.1 fun c => Life.fit_zero
        (fun j _ => by simp [List.getElem?_eq_none, c]) u), fun j u k => ?_⟩
      rw [same j u]
      by_cases c : k < m.values.val.length
      · rw [List.getElem?_range c]; rfl
      · simp [List.getElem?_eq_none, not_lt.1 c]
end Refine.MoulinMajorityFull.Coordinator.Cd
