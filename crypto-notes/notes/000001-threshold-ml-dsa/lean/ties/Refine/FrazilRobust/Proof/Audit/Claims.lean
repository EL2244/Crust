import Refine.FrazilRobust.Proof.Audit.Places
/-! # The claims on keys -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Values
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.sources (Want)
open frazil_robust.commit (At)
open Common (Bytes Vec)
open Refine.Mldsa (Gives)
open Rust.Scalar Refine.SeedEngine.Proof Refine.Frazil.Proof.Commit
open Refine.SeedEngine.Proof.Roots (sget vget vmut set_same set_other)
open Refine.SeedEngine.Proof.Gr (nats_at aget each_loop mask_spec)
open seed_engine (Abort)
open frazil_robust.letter (Reader)
open Refine.SeedEngine.Batch.Proof.Codes (unpack_some unpack_pack unpackQ_some unpackQ_pack unpackBits_some chunks chunk_length kBytes_kOf)
variable {p : Profile}

theorem elsK_at (l : List seed_engine.k.K) {i : ℕ} (h : i < l.length) : (elsK l)[i]! = elK l[i]! := by
  rw [getElem!_pos l i h, getElem!_pos _ i (by simpa [elsK] using h)]; simp [elsK]
theorem shown_at (o : List audit.Opening) {r : ℕ} (h : r < o.length) : (o.map shownIn)[r]!.keys = elsK o[r].keys.val := by
  rw [getElem!_pos _ r (by simpa using h), List.getElem_map]; rfl
theorem self_map {α : Type} [Inhabited α] (l : List α) : l = (List.range l.length).map (l[·]!) :=
  List.ext_getElem (by simp) fun i h _ => by simp [h]

theorem claimed_spec (o : Slice audit.Opening) (h32 : o.val.length ≤ 32) (ho : ∀ x ∈ o.val, x.keys.val.length = o.val.length) :
    audit.claimed o ⦃ r => r.map (elsK ·.val) = claimedKeys (o.val.map shownIn) ⦄ := by
  have big := usize_big
  have en : o.len.val = o.val.length := by simp
  obtain ⟨S, hS⟩ : ∃ S, S = o.val.map shownIn := ⟨_, rfl⟩
  have lS : S.length = o.val.length := by simp [hS]
  obtain ⟨A, hA⟩ : ∃ A : Prop, A = ∀ e ∈ pairsOf (List.range o.val.length), claimOn S e.1 e.2 = claimOn S e.2 e.1 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = (List.range o.val.length).map (fun r => S[r]!.keys[0]!) ++
    (pairsOf (List.range o.val.length)).map fun e => claimOn S e.1 e.2 := ⟨_, rfl⟩
  have goal : claimedKeys (o.val.map shownIn) = if A then some L else none := by
    rw [← hS, claimedKeys, lS, hA, hL]
    congr 3
    conv_lhs => rw [self_map S, List.map_map, lS]
    rfl
  have lL : L.length = o.val.length * (o.val.length + 1) / 2 := by
    rw [hL, List.length_append, List.length_map, List.length_map, List.length_range, pairs_length h32, (pairs_count _ h32).2]
  have claim (r : ℕ) (hr : r < o.val.length) (i : ℕ) (hi : i < o.val.length) : elK o.val[r].keys.val[i]! = S[r]!.keys[i]! := by
    rw [hS, shown_at _ hr, elsK_at _ (by rw [ho _ (List.getElem_mem _)]; exact hi)]
  have agree (a : A) (r : ℕ) (hr : r < o.val.length) (i : ℕ) (hi : i < o.val.length) : S[r]!.keys[i]! = L[placeAt o.val.length r i]! := by
    rw [hL, (at_place h32 hr hi _ _).2]
    split
    · subst i; rfl
    · split
      · rw [hA.mp a (i - 1, r) (mem_pairs.2 ⟨by omega, hr⟩), claimOn, if_pos (by omega), show i - 1 + 1 = i by omega]
      · rw [claimOn, if_neg (by omega)]
  unfold audit.claimed
  step as ⟨i, hi⟩
  have := Nat.mul_le_mul h32 (show o.val.length + 1 ≤ 33 by omega)
  refine spec_bind (Usize.mul_spec (by rw [en, hi, en]; omega)) fun m hm => spec_bind (Usize.div_spec m (by simp)) fun k hk => ?_
  replace hk : k.val = o.val.length * (o.val.length + 1) / 2 := by rw [hk, hm, hi, en]; rfl
  refine spec_bind (Draw.fromElem_spec _ _ rfl _) fun v hv => ?_
  refine spec_bind (Pₘ := fun z : alloc.vec.Vec seed_engine.k.K => z.val.length = L.length ∧ (A → elsK z.val = L)) ?_ fun z ⟨lz, hz⟩ => ?_
  · unfold audit.claimed_loop0
    refine index_loop _ (fun g (z : alloc.vec.Vec seed_engine.k.K) => z.val.length = L.length ∧
      (A → ∀ r < g, ∀ i < o.val.length, elK z.val[placeAt o.val.length r i]! = L[placeAt o.val.length r i]!)) _ _ _ _ (by simp)
      ⟨by rw [hv, List.length_replicate, hk, lL], by simp⟩ ?_ ?_
    · rintro r it it' z hr nx ⟨h1, h2⟩
      rw [en] at hr
      simp only [audit.claimed_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, Draw.mut_eq]
      step as ⟨x, hx⟩
      refine spec_bind (note_spec (A := A) (E := (L[·]!)) z.slice x.keys.deref o.len r (by omega) (by omega) (by rw [en, ← lL]; exact h1)
        (by rw [deref_val, en, hx]; exact ho _ (List.getElem_mem _)) fun a i hi => by
          rw [deref_val, en, hx, claim _ hr i (en ▸ hi), agree a _ hr i (en ▸ hi)]) fun s ⟨l, e⟩ => (spec_ok _).2 ⟨_, rfl, l.trans h1, fun a r' hr' i hi => ?_⟩
      refine e a _ ?_
      by_cases c : r' = r.val
      · exact .inr ⟨i, en ▸ hi, by rw [en, c]⟩
      · exact .inl (h2 a r' (by omega) i hi)
    · rintro it it' z nx ⟨h1, h2⟩
      simp only [audit.claimed_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, h1, fun a => List.ext_getElem (by simpa [elsK] using h1) fun k k1 k2 => ?_⟩
      obtain ⟨r, hr, i, hi, rfl⟩ := place_onto h32 (lL ▸ k2)
      rw [← getElem!_pos, ← getElem!_pos, elsK_at _ (h1 ▸ k2), h2 a r (en ▸ hr) i hi]
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ ∀ r < o.val.length, ∀ i < o.val.length, S[r]!.keys[i]! = elK z.val[placeAt o.val.length r i]!) ?_
    fun b hb => ?_
  · unfold audit.claimed_loop1
    refine spec_mono (all_loop _ (fun r => ∀ i < o.val.length, S[r]!.keys[i]! = elK z.val[placeAt o.val.length r i]!) _ _ _ (by simp) ?_ ?_)
      fun b hb => by simpa using hb
    · intro r it it' b _ hr nx
      rw [en] at hr
      simp only [audit.claimed_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨x, hx⟩
      refine spec_bind (differs_spec z.deref x.keys.deref o.len r (by omega) (by omega) (by rw [deref_val, en, lz, lL])
        (by rw [deref_val, en, hx]; exact ho _ (List.getElem_mem _))) fun c hc => (spec_ok _).2 ⟨_, rfl, ?_⟩
      simp only [deref_val, en, hx] at hc
      rw [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true, hc]
      exact and_congr_right' (forall₂_congr fun i hi => by rw [claim _ hr i hi])
    · intro it it' b nx
      simp [audit.claimed_loop1.body, nx]
  have same : b = true ↔ A := by
    refine hb.trans ⟨fun h => hA ▸ fun e he => ?_, fun a r hr i hi => ?_⟩
    · obtain ⟨u, w⟩ := mem_pairs.1 he
      rw [claimOn, claimOn, if_neg (by omega), if_pos u, h _ (by omega) _ w, h _ w _ (by omega), placeAt, placeAt, if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]
    · rw [agree a r hr i hi, ← hz a, elsK_at _ (by rw [lz, lL]; exact (at_place h32 hr hi id Prod.fst).1)]
  rw [goal]
  split <;> rename_i c
  · rw [if_pos (same.1 c), spec_ok, Option.map_some, hz (same.1 c)]
  · rw [if_neg (mt same.2 c), spec_ok]; rfl

/-- All keys of an attempt differ, and key i of a member stands at its place. -/
theorem keys_at (x : Site) {r i : ℕ} (hr : r < card x.members) (hi : i < card x.members) :
    x.keys.idxOf (x.keysOf (rising x.members)[r]!)[i]! = placeAt (card x.members) r i := by
  have h32 : card x.members ≤ 32 := Frazil.Proof.rising_le _
  have nd := Frazil.Proof.rising_nodup x.members
  have sorted := List.pairwise_iff_getElem.1 (Frazil.Proof.rising_sorted x.members)
  have lt : ∀ j ∈ rising x.members, j < 32 := fun _ => rising_32
  unfold Site.keys Site.keysOf Site.others card at *
  generalize rising x.members = l at *
  have mono {a b : ℕ} (h : a < b) (hb : b < l.length) : l[a]! < l[b]! ∧ l[b]! < 32 := by
    rw [getElem!_pos l a (by omega), getElem!_pos l b hb]; exact ⟨sorted a b _ hb h, lt _ (List.getElem_mem _)⟩
  have inj {a b : ℕ} (ha : a < l.length) (hb : b < l.length) (e : l[a]! = l[b]!) : a = b := by
    rcases lt_trichotomy a b with c | c | c
    · have := (mono c hb).1; omega
    · exact c
    · have := (mono c ha).1; omega
  have form : l.map x.noise ++ (pairsOf l).map (fun e => x.term e.1 e.2) =
      (List.range l.length).map (fun r => x.noise l[r]!) ++ (pairsOf (List.range l.length)).map fun e => x.term l[e.1]! l[e.2]! := by
    conv_lhs => rw [self_map l, pairs_map, List.map_map, List.map_map]
    rfl
  have nodup : (l.map x.noise ++ (pairsOf l).map fun e => x.term e.1 e.2).Nodup := by
    rw [form]
    refine List.nodup_append.2 ⟨List.nodup_range.map_on fun a ha b hb e => inj (List.mem_range.1 ha) (List.mem_range.1 hb) ?_,
      (List.Nodup.of_map _ ((pairs_count _ h32).1 ▸ List.nodup_range)).map_on fun a ha b hb e => ?_, fun u hu w hw e => ?_⟩
    · have := congrArg (·.1) e
      simp only [Site.noise, noiseKey] at this; omega
    · obtain ⟨a1, a2⟩ := mem_pairs.1 ha
      obtain ⟨b1, b2⟩ := mem_pairs.1 hb
      have := congrArg (·.1) e
      have ma := mono a1 a2
      have mb := mono b1 b2
      simp only [Site.term, termKey, min_eq_left ma.1.le, max_eq_right ma.1.le, min_eq_left mb.1.le, max_eq_right mb.1.le] at this
      exact Prod.ext (inj (by omega) (by omega) (by omega)) (inj a2 b2 (by omega))
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hw
      have := congrArg (·.1) e
      have : l[a]! < 32 := by rw [getElem!_pos l a (List.mem_range.1 ha)]; exact lt _ (List.getElem_mem _)
      simp only [Site.noise, noiseKey, Site.term, termKey] at *; omega
  obtain ⟨inside, e⟩ := at_place h32 hr hi (fun r => x.noise l[r]!) fun e => x.term l[e.1]! l[e.2]!
  have len : (l.map x.noise ++ (pairsOf l).map fun e => x.term e.1 e.2).length = l.length * (l.length + 1) / 2 := by
    rw [form, List.length_append, List.length_map, List.length_map, List.length_range, pairs_length h32, (pairs_count _ h32).2]
  refine (congrArg (List.idxOf · _) ?_).trans (nodup.idxOf_getElem (placeAt l.length r i) (len ▸ inside))
  rw [← getElem!_pos (l.map x.noise ++ _), form, e]
  rcases i with _ | i
  · rfl
  · rw [if_neg (by omega), List.getElem!_cons_succ, getElem!_pos l r hr, nd.erase_getElem,
      getElem!_pos _ i (by simp [List.length_eraseIdx, hr]; omega), List.getElem_map, List.getElem_eraseIdx]
    split <;> rename_i c
    · rw [if_pos (show i + 1 ≤ r from c), Nat.add_sub_cancel, getElem!_pos l i, Site.term, Site.term, min_comm, max_comm, Nat.add_comm]
    · rw [if_neg (show ¬ i + 1 ≤ r from c), getElem!_pos l (i + 1) hi]

theorem false_keys_spec (hp : Robust p) (a : At) (ha : (siteIn a).Fits p) (o : Slice audit.Opening) (keys : Slice seed_engine.k.K)
    (lo : o.val.length = p.t.val) (ho : ∀ x ∈ o.val, x.keys.val.length = p.t.val) (lk : keys.val.length = p.t.val * (p.t.val + 1) / 2) :
    audit.false_keys a o keys ⦃ r => r.val = falseClaims (siteIn a) (o.val.map shownIn) (elsK keys.val) ⦄ := by
  have sz := hp.numbers
  have ec : card (siteIn a).members = p.t.val := ha.panels.2.1.trans hp.panels.2.2
  unfold audit.false_keys audit.false_keys_loop falseClaims
  rw [aget _ _ (by simp), bind_tc_ok]
  refine spec_bind (Frazil.Proof.rising_spec _) fun v hv => ?_
  rw [← site_members] at hv
  have lv : v.val.length = p.t.val := by rw [← nats_length, hv]; exact ec
  have en : v.len.val = p.t.val := (vec_len_val v).trans lv
  set f := fun x : ℕ × Shown => if x.2.keys = ((siteIn a).keysOf x.1).map fun w => (elsK keys.val)[(siteIn a).keys.idxOf w]! then none else some x.1
  have lz : ((rising (siteIn a).members).zip (o.val.map shownIn)).length = p.t.val := by rw [List.length_zip, List.length_map, lo, ← card, ec, min_self]
  refine index_loop _ (fun g (u : U32) => u.val = setOf ((((rising (siteIn a).members).zip (o.val.map shownIn)).take g).filterMap f)) _ _ _ _
    (by simp) rfl ?_ ?_
  · intro r it it' u hr nx hu
    rw [en] at hr
    have mem := hv ▸ at_mem (lv ▸ hr)
    have lt := rising_32 mem
    have er : (rising (siteIn a).members)[r.val]! = (v.val[r.val]!).val := by rw [← hv, nats_at]
    simp only [audit.false_keys_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vget v r (by omega), lift]
    step as ⟨x, hx⟩
    have lx : x.keys.val.length = p.t.val := ho x (hx ▸ List.getElem_mem _)
    refine spec_bind (differs_spec keys x.keys.deref v.len r (by omega) (by omega) (en ▸ lk) (by rw [deref_val, en, lx])) fun b hb => ?_
    rw [deref_val, en] at hb
    have same : b = false ↔ elsK x.keys.val = ((siteIn a).keysOf (v.val[r.val]!).val).map fun w => (elsK keys.val)[(siteIn a).keys.idxOf w]! := by
      have lw : ((siteIn a).keysOf (v.val[r.val]!).val).length = p.t.val := by
        rw [Site.keysOf, List.length_cons, List.length_map, Site.others, List.length_erase_of_mem mem, ← card]; omega
      have one (i : ℕ) (hi : i < p.t.val) : (((siteIn a).keysOf (v.val[r.val]!).val).map fun w => (elsK keys.val)[(siteIn a).keys.idxOf w]!)[i]! =
          elK keys.val[placeAt p.t.val r.val i]! := by
        rw [getElem!_pos _ i (by rwa [List.length_map, lw]), List.getElem_map, ← getElem!_pos, ← er, keys_at _ (ec ▸ hr) (ec ▸ hi), ec,
          elsK_at _ (lk ▸ (at_place (by omega) hr hi id Prod.fst).1)]
      refine hb.trans ⟨fun h => List.ext_getElem (by rw [List.length_map, lw, elsK, List.length_map, lx]) fun i h1 h2 => ?_, fun h i hi => ?_⟩
      · have hi : i < p.t.val := by simpa [elsK, lx] using h1
        rw [← getElem!_pos, ← getElem!_pos, one i hi, elsK_at _ (by omega), h i hi]
      · rw [← one i hi, ← h, elsK_at _ (by omega)]
    step as ⟨m, hm, _⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), List.getElem_zip, List.getElem_map, ← hx, ← getElem!_pos, er, Option.toList_some,
      List.filterMap_append, setOf, List.foldl_append, ← setOf, ← hu, UScalar.val_or, hm]
    cases b
    · rw [List.filterMap_cons_none (show f _ = none from if_pos (same.1 rfl))]; simp
    · rw [List.filterMap_cons_some (show f _ = some _ from if_neg (mt same.2 (by simp))), Nat.shiftLeft_eq, U32.size, U32.numBits]
      generalize (v.val[r.val]!).val = j at lt
      simpa using congrArg (u.val ||| ·) (Nat.mod_eq_of_lt (Nat.pow_lt_pow_right one_lt_two lt))
  · intro it it' u nx hu
    simp only [audit.false_keys_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by omega)] at hu⟩

end Refine.FrazilRobust.Proof.Values
