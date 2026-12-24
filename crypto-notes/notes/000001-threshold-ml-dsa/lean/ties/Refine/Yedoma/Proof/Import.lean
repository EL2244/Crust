import Refine.Yedoma.Proof.Import.Split
/-! # The import of a key -/
noncomputable section
namespace Refine.Yedoma.Import
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Classical ControlFlow
open Refine.SeedEngine (Matches Words64 Tape manyBelowQ manyBelowP pack digest oracle)
open Refine.Mldsa (Gives read)
open Common (Bytes q)
open Fips204 (Rq ml65 real skDecode modq)
open Refine.Mldsa (vq AllRed IsSecret)
open Refine.SeedEngine.Proof

theorem sharings_shape {p t long short all} (e : sharings p t long short = some all) : all.tail.length = p.slots ∧
    all.length = 1 + p.slots ∧ (∀ rows ∈ all, rows.length = p.f + 1) ∧ all.headI.getLast? = some long ∧
    ∀ rows ∈ all.tail, rows.getLast? = some short := by
  obtain ⟨⟨first, i⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨rest, j⟩, e3, e4⟩ := Option.bind_eq_some_iff.1 e2
  obtain rfl : (first ++ [long]) :: rest = all := Option.some.inj e4
  have one (l : List ℕ) (acc : List (List (List ℕ))) (i : ℕ) (h : l.foldlM (fun (x : List (List (List ℕ)) × ℕ) _ => do
      let (rows, i) ← draws t true p.f x.2
      pure (x.1 ++ [rows ++ [short]], i)) (acc, i) = some (rest, j))
      (ha : ∀ r ∈ acc, r.length = p.f + 1 ∧ r.getLast? = some short) :
      rest.length = acc.length + l.length ∧ ∀ r ∈ rest, r.length = p.f + 1 ∧ r.getLast? = some short := by
    induction l generalizing acc i with
    | nil => cases h; exact ⟨rfl, ha⟩
    | cons a l ih =>
      obtain ⟨⟨acc', i''⟩, g1, g2⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨rows, i3⟩, g3, g4⟩ := Option.bind_eq_some_iff.1 g1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj g4)
      obtain ⟨a1, a2⟩ := ih _ _ g2 fun r hr => (List.mem_append.1 hr).elim (ha r) fun hr => by
        obtain rfl := List.mem_singleton.1 hr
        exact ⟨by rw [List.length_append, draws_length g3]; rfl, by simp⟩
      exact ⟨by rw [a1]; simp only [List.length_append, List.length_cons, List.length_nil]; omega, a2⟩
  obtain ⟨a1, a2⟩ := one _ _ _ e3 (by simp)
  have a1 : rest.length = p.slots := by simpa using a1
  refine ⟨a1, by rw [List.length_cons, a1, Nat.add_comm], fun r hr => ?_, by simp, fun r hr => (a2 r hr).2⟩
  rcases List.mem_cons.1 hr with rfl | hr
  · rw [List.length_append, draws_length e1]; rfl
  · exact (a2 r hr).1

theorem points_residues (short x rows) : Residues (if short = true then 1021 else q) 2816 (points (if short = true then 1021 else q) x rows) :=
  ⟨points_length .., points_lt short x rows⟩

theorem share_formed {G : Group} {all j} (f : G.Formed) (ls : all.tail.length = G.profile.slots) (hj : j < G.profile.n) :
    (share G all j).Formed := by
  unfold share Share.Formed
  refine ⟨f, hj, ?_, ?_, fun x hx => ?_⟩
  · simpa only [Bool.false_eq_true, if_false] using points_residues false (j + 1) all.headI
  · rw [List.length_map, List.length_zipIdx, ls]
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    simpa only [if_true] using points_residues true (j + 1 + y.2) y.1
theorem admit_formed (owner k) {s : Share} (h : s.Formed) : (admit owner k s).Formed := h
theorem take_string (s : Share) (fs : s.Formed) {G owner id} (stored) (k : seed_engine.keys.Keys) (hG : s.group = G) (hj : s.me = k.me.val)
    (lr : id.length = 64) (ek : G.kid = kid owner k.name id G) (hf : G.profile.Fits k.terms)
    (hh : G.holders = k.terms.holders) (plain : k.tag.digest.val = []) {dealer kems} (known : Recorded k dealer kems)
    (kind : G.profile.Kind k) :
    take G.profile owner stored k dealer kems G.pk (SeedEngine.ended "yedoma/string" (G.bytes ++ le 1 k.me.val ++ id ++ s.vectors)) =
      if G.kid ∈ stored then .error .Used else .ok (admit owner k s) := by
  subst hG
  rw [← hj]
  have f := fs.1
  have lG := bytes_len f.2.1 f.2.2.1.1
  have n31 := f.1.sizes.2.2.2.2.2
  have hm := fs.2.1
  have l1 : (s.group.bytes ++ le 1 s.me).length = 4585 := by simp [lG]
  have l2 : (s.group.bytes ++ le 1 s.me ++ id).length = 4649 := by simp [lG, lr]
  rw [take, ended_cut, if_pos rfl, taken, if_neg (by rw [List.length_append, l2]; omega), List.drop_left' l2, List.append_assoc _ id, List.drop_left' l1,
    List.take_left' lr, List.append_assoc, List.take_left' lG, Group.decode_bytes _ f, List.getElem!_append_right _ _ _ lG.le, lG,
    Nat.sub_self]
  show (if _ then _ else _) = _
  rw [if_pos ⟨rfl, hh, rfl, hf, by rw [← hj]; simp [le_succ, Fin.ofNat]; omega, known, kind, plain, ek⟩, ← hj, Share.ofVectors_vectors s fs]
  rfl

theorem completes : ImportCompletes := by
  intro p terms kems owner setup sk fresh l e
  unfold split at e
  split at e
  · cases e
  split at e
  · cases e
  split at e
  · cases e
  rename_i hv ht hl
  rw [not_not] at hv ht hl
  split at e
  · cases e
  rename_i G₀ hc
  obtain ⟨c1, c2, c3, c4, c5⟩ := checked_profile hc
  obtain ⟨all, e1, e2⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨ls, a1, a2, a3, a4⟩ := sharings_shape e1
  obtain rfl := Except.ok.inj e2
  refine ⟨G₀, all, hc, e1, by rw [List.length_map, List.length_range], a1, a2, a3, a4, fun k dealer stored k1 known k3 hj plain kind => ?_⟩
  have k2 : k.terms.holders = terms.holders := array_ext (bytes_injective (known.2.2.2.trans ht.2.2.2.symm))
  have lr : (read (stream owner setup G₀ sk fresh) 0 64).length = 64 := by simp [Mldsa.read]
  generalize read (stream owner setup G₀ sk fresh) 0 64 = id at lr ⊢
  have ep : G₀.pk = ({ G₀ with kid := kid owner setup id G₀ } : Group).pk := rfl
  rw [ep]
  generalize hG : ({ G₀ with kid := kid owner setup id G₀ } : Group) = G
  have ek : G.kid = kid owner k.name id G := by rw [← hG, k3]; rfl
  have ep : G.profile = p := by rw [← hG]; exact c1
  have eh : G.holders = k.terms.holders := by rw [← hG, k2]; exact c2
  have f : G.Formed := by
    rw [← hG]
    exact ⟨c1 ▸ hv, by show G₀.rho.length = 32; rw [c4]; simp [skDecode, Fips204.part, hl], c5, c3⟩
  have fs := share_formed (all := all) f (ep ▸ ls) (ep ▸ hj)
  have k1' : G.profile.Fits k.terms := by rw [ep]; exact k1
  dsimp only
  refine ⟨?_, ?_, rfl, ?_⟩
  · exact admit_formed owner k fs
  · exact Share.bind_fits _ ⟨k1', eh.symm, rfl, ep ▸ kind⟩
  rw [getElem!_pos _ _ (by rwa [List.length_map, List.length_range]), List.getElem_map, List.getElem_range, ← ep]
  exact take_string _ fs stored k rfl rfl lr ek k1' eh plain known (ep ▸ kind)

end Import
theorem Proof.onImports : OnImports := fun W c owner => ⟨Import.take_spec W c owner, Import.split_spec W c owner⟩
theorem Proof.importCompletes : ImportCompletes := Import.completes

end Refine.Yedoma
