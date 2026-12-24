import Refine.StatelessKeygen.Proof.PartyStartKeys
import Refine.StatelessKeygen.Proof.KeySets
/-! # The stored keys as bytes, and that the signer takes them -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 str8 ascii Gives)
open Refine.Nunatak (RustTag)
open Refine.Stateless (Shaped)

theorem range_flat {α : Type} [Inhabited α] (l : List α) (f : α → Bytes) :
    (List.range l.length).flatMap (fun i => f l[i]!) = l.flatMap f := by
  have : (List.range l.length).map (l[·]!) = l := List.ext_getElem (by simp) fun i h1 h2 => by simp [h2]
  conv_rhs => rw [← this]
  rw [List.flatMap_map]
theorem flat_four {N : Usize} (a : Std.Array (Std.Array U8 N) 4#usize) :
    (List.range 4).flatMap (fun j => bytes (a.val[j]!).val) = (strings a.val).flatten := by
  rw [four_ext (l := strings a.val) (f := fun j => bytes (a.val[j]!).val) (by simp)
    fun i hi => strings_getElem! (by simpa using hi), four, List.flatMap_def]
theorem skip_own {me : ℕ} (h : me < 4) (f g : ℕ → Bytes) (e : ∀ j < 4, j ≠ me → f j = g j) :
    (List.range 4).flatMap (fun j => if j = me then [] else f j) = (others me me).flatMap g := by
  interval_cases me <;> simp [others, List.range_succ, e]
theorem tagged_stored {v : List RustTag} (h : ∀ x ∈ v, Low x.val) : Stateless.Stored.tagged v = tagged v := by
  rw [Stateless.Stored.tagged, range_flat v fun t => Nunatak.tagBytes (Stateless.Stored.tagOf t)]
  refine List.flatMap_congr fun t ht => tagBytes_eq (Stateless.residues (by simp) fun r hr => ?_)
  rw [getElem!_pos _ r (by simpa using hr)]
  exact h t ht _ (List.getElem_mem _)
theorem flat_inj {α : Type} {f : α → Bytes} {n : ℕ} {P : α → Prop} (hn : 0 < n) (hl : ∀ x, (f x).length = n)
    (hf : ∀ x y, P x → P y → f x = f y → x = y) : ∀ {a b : List α}, (∀ x ∈ a, P x) → (∀ x ∈ b, P x) →
    a.flatMap f = b.flatMap f → a = b
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, e => by have := congrArg List.length e; simp [hl y] at this; omega
  | x :: _, [], _, _, e => by have := congrArg List.length e; simp [hl x] at this; omega
  | x :: a, y :: b, ha, hb, e => by
    obtain ⟨e1, e2⟩ := List.append_inj (by simpa using e) ((hl x).trans (hl y).symm)
    rw [hf x y (ha x (by simp)) (hb y (by simp)) e1,
      flat_inj hn hl hf (fun z hz => ha z (by simp [hz])) (fun z hz => hb z (by simp [hz])) e2]
theorem tagged_inj {a b : List RustTag} (ha : ∀ x ∈ a, Low x.val) (hb : ∀ x ∈ b, Low x.val) : tagged a = tagged b ↔ a = b := by
  refine ⟨flat_inj (n := 27) (P := fun x => Low x.val) (by omega) (fun x => by simpa [tagged] using tagged_length [x])
    (fun x y hx hy e => Std.Array.ext _ _ ?_) ha hb, fun e => e ▸ rfl⟩
  refine flat_inj (n := 3) (P := fun z : U32 => z.val < q) (by omega) (by simp) (fun u v hu hv e => ?_) hx hy e
  exact UScalar.eq_of_val_eq (Nunatak.le_inj (hu.trans (by norm_num [q])) (hv.trans (by norm_num [q])) e)
variable [Outside] {E : Setting} {d : Disk} {f : Final} {l : Last} {k : keys.Keys}
theorem IsStored.set (h : IsStored E d f l k) (hm : d.me < 4) {W g : ℕ} (hW : W < 4) (ne : W ≠ d.me)
    (hg : g = (givers d.me W).1 ∨ g = (givers d.me W).2) : (∀ x ∈ Stateless.Stored.setOf k W g, Low x.val) ∧
      tagged (Stateless.Stored.setOf k W g) = (l.sets W g).elim [] (·.1) := by
  obtain ⟨eg, f1, f2, -⟩ := givers_facts hm hW ne
  have := h.tags W hW g (by omega)
  rw [if_pos ⟨ne, by simpa [eg] using hg⟩] at this
  exact this
theorem IsStored.form (h : IsStored E d f l k) (hm : d.me < 4) {W : ℕ} (hW : W < 4) (ne : W ≠ d.me) :
    Stateless.Stored.form k W = let a := (l.sets W (givers d.me W).1).elim [] (·.1); let b := (l.sets W (givers d.me W).2).elim [] (·.1)
      if a = [] then (if b = [] then 0 else 2) else if b = [] then 1 else if a = b then 4 else 3 := by
  obtain ⟨a1, a2⟩ := h.set hm hW ne (.inl rfl)
  obtain ⟨b1, b2⟩ := h.set hm hW ne (.inr rfl)
  have nil {x : List RustTag} (hx : ∀ y ∈ x, Low y.val) : tagged x = [] ↔ x = [] := tagged_inj (b := []) hx nofun
  simp only [← a2, ← b2, nil a1, nil b1, tagged_inj a1 b1, Stateless.Stored.form, Stateless.Stored.formOf, h.names.1]
  rfl
theorem IsStored.enc (h : IsStored E d f l k) (hm : d.me < 4) :
    E.storedBytes d f l = Stateless.Stored.enc k ++ E.G "stored-keys" (Stateless.Stored.enc k) := by
  have me := h.names.1
  have t0 : ((List.range 1536).flatMap fun i => le 2 (4096 - (k.t0.val[i]!).val).toNat) =
      (List.ofFn (low fun i => f.t[i.val]!)).flatMap fun v => le 2 (4096 - v).toNat := by
    rw [← show ints k.t0.val = _ from h.key.2.2, ← show k.t0.val.length = 1536 from h.key.2.2.length, range_flat k.t0.val fun x => le 2 (4096 - x.val).toNat,
      ints, List.flatMap_map]
  have pieces := skip_own hm (fun j => Stateless.Stored.values (k.pieces.val[j]!).val)
    (fun i => (first 2816 (f.piece i)).flatMap (le 3 ·.val)) fun j hj ne => by
      have := h.pieces j hj
      rw [if_neg ne] at this
      rw [← this.2, Stateless.Stored.values, range_flat _ fun x : U32 => le 3 x.val, vals, List.flatMap_map]
      exact List.flatMap_congr fun x hx => by rw [val_cast (this.1 x hx)]
  have marks : four (Stateless.Stored.mark k) = (∑ i ∈ Finset.range 4, if i ≠ d.me ∧ E.signingPair d f i = none then 2 ^ i else 0) ::
      (others d.me d.me).map (Stateless.Stored.form k) := by
    have flags : Stateless.Stored.flags k 4 = ∑ i ∈ Finset.range 4, if i ≠ d.me ∧ E.signingPair d f i = none then 2 ^ i else 0 :=
      Finset.sum_congr rfl fun i hi => by rw [h.pairs.2.1, four_getElem! _ (by simpa using hi)]; simp
    rw [← flags]
    generalize d.me = j at hm me
    interval_cases j <;> simp [four, others, List.range_succ, Stateless.Stored.mark, Stateless.Stored.other, me]
  have forms : (others d.me d.me).map (Stateless.Stored.form k) = _ :=
    List.map_congr_left fun W hW => h.form hm (mem_others.1 hW).1 (mem_others.1 hW).2.1
  have sets := skip_own hm (Stateless.Stored.stored k) _ fun W hW ne => Eq.trans (by
    obtain ⟨a1, a2⟩ := h.set hm hW ne (.inl rfl)
    obtain ⟨b1, b2⟩ := h.set hm hW ne (.inr rfl)
    rw [← a2, ← b2, ← tagged_stored a1, ← tagged_stored b1, Stateless.Stored.stored, me]; rfl)
    (congrArg (fun n => (l.sets W (givers d.me W).1).elim [] (·.1) ++
      if n = 4 then [] else (l.sets W (givers d.me W).2).elim [] (·.1)) (h.form hm hW ne))
  have short : Stateless.Stored.Short k ↔ four (Stateless.Stored.mark k) = [0, 4, 4, 4] ∧ strings k.names.val = four fun _ => zeros 64 := by
    refine and_congr ⟨fun x => by simp [four, List.range_succ, x], fun x i hi => ?_⟩
      ⟨fun x => four_ext (by simp) fun i hi => (strings_getElem! (by simpa using hi)).trans (x i hi), fun x i hi => ?_⟩
    · rw [← four_getElem! (Stateless.Stored.mark k) hi, x]; interval_cases i <;> rfl
    · rw [← strings_getElem! (by simpa using hi), x, four_getElem! _ hi]; rfl
  have last (x) (e : Stateless.Stored.enc k = x) : x ++ E.G "stored-keys" x =
    Stateless.Stored.enc k ++ E.G "stored-keys" (Stateless.Stored.enc k) := e ▸ rfl
  refine last _ ?_
  rw [Stateless.Stored.enc, Stateless.Stored.tail, flat_four, flat_four, flat_four, t0, me, pieces, sets,
    show ((List.range 4).flatMap fun i => le 1 (Stateless.Stored.mark k i)) = (four (Stateless.Stored.mark k)).flatMap n1 by
      rw [four, List.flatMap_map], h.names.2.1, h.names.2.2.1, h.names.2.2.2, h.key.1, h.seeds, h.pairs.1]
  simp only [short, h.pairs.2.2, marks, forms, List.append_assoc]

theorem IsStored.loads (h : IsStored E d f l k) (s : Shaped k) (hm : d.me < 4)
    (nz : ∀ i, ∀ key ∈ E.signingPair d f i, key ≠ zeros 32 ∧ E.pairName d f i ≠ zeros 64) :
    Stateless.Stored.Tidy k ∧ Stateless.Stored.Zeroed k := by
  have me := h.names.1
  have zero (a : Std.Array U8 32#usize) : (∀ i < 32, (a.val[i]!).val = 0) ↔ bytes a.val = zeros 32 := by
    rw [← Stateless.zero_iff]
    refine ⟨fun x => List.eq_replicate_iff.2 ⟨by simp, fun b hb => ?_⟩, fun x y hy => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
      exact Fin.ext (x y hy)
    · exact congrArg Fin.val ((List.eq_replicate_iff.1 x).2 _ (List.mem_map.2 ⟨y, hy, rfl⟩))
  have lack (j) (hj : j < 4) : (j = k.me.val ∨ k.lacks.val[j]! = true) ↔ E.signingPair d f j = none := by
    rw [h.pairs.2.1, four_getElem! _ hj, me]
    by_cases c : j = d.me
    · simp [c, Setting.signingPair, Setting.pairKey, partsOf_self]
    · simp [c]
  refine ⟨⟨(zero _).2 ?_, ⟨?_, ?_⟩, fun j hj g hg c => ?_, .inr fun j hj => ?_, h.key.2.1, fun i hi => ?_⟩, fun j hj => ?_⟩
  · rw [← strings_getElem! (by simpa [me] using hm), h.seeds, me, four_getElem! _ hm, if_pos rfl]
  · have := h.pieces _ hm
    rw [if_pos rfl] at this
    rw [me]; exact List.length_eq_zero_iff.1 this.length
  · rw [h.pairs.2.1, me, four_getElem! _ hm]; simp
  · obtain ⟨a, b⟩ := h.tags j hj g hg
    rw [if_neg fun x => by have := mem_others.1 x.2; have := x.1; omega] at b
    exact (tagged_inj (b := []) a nofun).1 b
  · rw [lack j hj, ← strings_getElem! (by simpa using hj), h.pairs.2.2, four_getElem! _ hj]
    cases e : E.signingPair d f j with
    | none =>
      have : E.partsOf d.σ d.parts d.me j = none := by simpa [Setting.signingPair, Setting.pairKey] using e
      simp [Setting.pairName, this, zeros]
    | some key => simpa [zeros] using (nz j key e).2
  · have := Stateless.t1_bits (PK.of (fix 32 f.ρ, matrix f.ρ) fun i => f.t[i.val]!) ⟨i, hi⟩
    have b := ZMod.val_lt (f.t[i]!)
    rw [h.key.1, (Nunatak.ints_iff.1 h.key.2.2).2 ⟨i, hi⟩, publicKey, show Nunatak.bitsAt 10 _ 32 i = _ from this]
    simp only [PK.of, high_form, low_form, modpm, Fin.val_ofNat, q] at b ⊢
    split <;> omega
  · rw [zero, lack j hj, ← strings_getElem! (by simpa using hj), h.pairs.1, four_getElem! _ hj]
    cases e : E.signingPair d f j with
    | none => simp
    | some key => simpa using (nz j key e).1
variable (law : Laws E.toCalls) {x : keygen.Party} {p : Party}
/-- stored gives nothing, or the encoding of keys that the final state gives. -/
theorem stored_cases (h : Holds E x p) : (keygen.Party.stored x = ok none ∧ E.stored p = none) ∨
    ∃ f ∈ p.final, ∃ l ∈ p.disk.last, ∃ k, IsStored E p.disk f l k ∧ Shaped k ∧
      keygen.Party.stored x = (do let v ← keys.Keys.encode k; ok (some v)) ∧ E.stored p = some (E.storedBytes p.disk f l) := by
  have hf := h.final
  have hl : p.disk.last = x.disk.last.map toLast := by rw [← h.disk.1]; rfl
  unfold keygen.Party.stored Setting.stored
  cases e1 : x.done <;> cases e2 : p.final <;> rw [e1, e2] at hf <;> try exact hf.elim
  · simp [core.option.Option.as_ref, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  rename_i dn f
  cases e3 : x.disk.last with
  | none => have := h.last.1; simp [e2, hl, e3] at this
  | some l =>
    simp only [core.option.Option.as_ref, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok, hl, e3,
      Option.map_some, Option.bind_some]
    cases e4 : l.finished
    · exact .inl ⟨rfl, if_neg fun c => by simpa [toLast, e4] using c.1⟩
    obtain ⟨r, er, hr⟩ := spec_imp_exists (keys_of_spec x.disk dn l h.disk.2 (h.disk.2.last l e3) (h.disk.1 ▸ hf)
      (by rw [← h.purpose.2.2.2, ← h.disk.1]; rfl))
    simp only [if_true, er, bind_tc_ok]
    cases r with
    | Err a => exact .inl ⟨rfl, if_neg fun c => hr c.2⟩
    | Ok k => exact .inr ⟨f, rfl, _, rfl, k, h.disk.1 ▸ hr.2.1, hr.2.2, rfl, if_pos ⟨e4, hr.1⟩⟩
include law
theorem views_return : ∀ v p x, Brief p → Brief x → oracle.view_at v p x ⦃ _ => True ⦄ :=
  fun v p x hp hx => spec_mono (law.viewAt v p x hp hx) fun _ _ => trivial
theorem stored_spec (h : Holds E x p) : keygen.Party.stored x ⦃ r => r.map (bytes ·.val.val) = E.stored p ⦄ := by
  rcases stored_cases h with ⟨e1, e2⟩ | ⟨f, -, l, -, k, hk, s, e1, e2⟩
  · rw [e1, e2]; exact (spec_ok _).2 rfl
  have hm : p.disk.me < 4 := h.me ▸ h.me_lt
  rw [e1, e2, hk.enc hm]
  obtain ⟨v, e, y, dg, ey, ed, ev⟩ := spec_imp_exists (Stateless.Stored.encode_spec (views_return law) k s)
  rw [e, bind_tc_ok, spec_ok]
  have len : y.val.length < 2 ^ 60 := by
    have a := Stateless.Stored.enc_length s
    have b := Stateless.Stored.sets_le k 3
    have c := Stateless.Stored.tail_length k
    rw [← ey, bytes_length] at a
    split at c <;> omega
  have : keys.stored_digest k.rules y ⦃ r => bytes r.val = E.G "stored-keys" (bytes y.val) ⦄ := by
    unfold keys.stored_digest
    simp only [lift, bind_tc_ok]
    exact spec_mono (view_at_spec law _ _ y (by simp) len) fun _ e => by rw [e "stored-keys" rfl, hk.names.2.2.1]; rfl
  rw [ed, spec_ok] at this
  rw [Option.map_some, ev, bytes_append, this, ey]
omit [Outside] law in
theorem loads_hold : Loads := fun E law x p c h e nz => by
  rcases stored_cases h with ⟨e1, -⟩ | ⟨f, hf, l, hl, k, hk, s, e1, -⟩
  · simp [e1] at e
  obtain ⟨t, z⟩ := hk.loads s (h.me ▸ h.me_lt) (nz f hf)
  have early : Stateless.NoLater k.rules := fun u eu => by
    have := law.rules
    rw [eu, spec_ok] at this
    rw [hk.names.2.2.1, this]
  obtain ⟨v, ev, -, back, -⟩ := spec_imp_exists
    (Stateless.Stored.encode_decode (views_return law) (spec_mono law.rules fun _ _ => trivial) k early s t)
  rw [e1, ev, bind_tc_ok] at e
  obtain rfl : v = c := by simpa using e
  exact ⟨⟨k, none⟩, by simp [party.Party.decode, back z, core.result.Result.Insts.CoreOpsTry.branch, party.Party.new],
    f, hf, l, hl, hk⟩
theorem loads_spec (h : Holds E x p) (c) (e : keygen.Party.stored x = ok (some c))
    (nz : ∀ f ∈ p.final, ∀ i, ∀ key ∈ E.signingPair p.disk f i, key ≠ zeros 32 ∧ E.pairName p.disk f i ≠ zeros 64) :
    ∃ y, party.Party.decode c.val.deref = ok (.Ok y) := (loads_hold E law x p c h e nz).imp fun _ g => g.1

end Refine.StatelessKeygen
