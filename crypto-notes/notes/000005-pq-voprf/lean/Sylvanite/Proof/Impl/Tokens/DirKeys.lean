import Sylvanite.Proof.Impl.Tokens.DirRenew
import Sylvanite.Spec.Tokens.Lists
import Sylvanite.Proof.Math.Tokens.DirCommon
import Sylvanite.Witness.Tokens.Directory
/-! Key consistency for the Rust functions. -/
open Aeneas Aeneas.Std Result sylvanite_tokens
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok Keys

theorem vec_eq {α} {a b : alloc.vec.Vec α} (h : a.val = b.val) : a = b := by
  ext1; exact h

theorem entryV_inj : Function.Injective entryV := by
  rintro ⟨k, x, a, b⟩ ⟨k', x', a', b'⟩ h
  simp only [entryV, Entry.mk.injEq, bytesV_inj] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [UScalar.eq_of_val_eq h1, UScalar.eq_of_val_eq h3, UScalar.eq_of_val_eq h4, vec_eq h2]

theorem dirV_inj : Function.Injective dirV := by
  rintro ⟨u, k⟩ ⟨u', k'⟩ h
  simp only [dirV, Directory.mk.injEq, bytesV_inj] at h
  rw [vec_eq h.1, vec_eq (List.map_injective_iff.2 entryV_inj h.2)]

theorem consistentV_inj : Function.Injective consistentV := by
  rintro ⟨d⟩ ⟨d'⟩ h
  rw [show d = d' from dirV_inj (congrArg Dir.Consistent.listed h)]

theorem of_ok {α} {x : Result α} {p : α → Prop} {a} (h : x ⦃ p ⦄) (e : x = ok a) : p a := (WP.spec_ok _).1 (e ▸ h)

theorem gives_of {α β : Type} {v : α → β} {x m a} (h : x ⦃ r => Gives v r m ⦄) (e : x = ok (.Ok a)) : m = some (v a) :=
  of_ok (p := fun r => Gives v r m) h e

theorem hist {w h} (H : History w h) : Dir.Hist w.val (h.map mirrorV) := by
  induction H with
  | first e => exact .first (gives_of (first_spec ..) e)
  | next _ e ih => exact .next ih (gives_of (next_spec ..) e)

theorem fresh {s g h d a} (hs : s + g ≤ 86400) (f : Fresh s g h d a) : Dir.Served (h.map mirrorV) (dirV d) a := by
  obtain ⟨t, p, m', q, a, rfl, rfl, b⟩ := f
  refine ⟨p.map mirrorV, mirrorV m', q.map mirrorV, by simp, rfl, fun y hy => ?_⟩
  obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
  have := b y' hy'
  simp only [mirrorV, Dir.maxAge]; omega

/-- One key at a time, if clock error and cache age add up to at most a day. -/
theorem one_key {s g} (hs : s + g ≤ 86400) : OneKey s g := fun _ _ c c' a a' _ _ _ _ _ H C C' l l' n x x' =>
  (Dir.same_key (c := ⟨dirV c.listed, a⟩) (c' := ⟨dirV c'.listed, a'⟩) (hist H) (fresh hs C) (fresh hs C') l l' n
    (of_ok (current_spec ..) x).symm (of_ok (current_spec ..) x').symm).imp_left fun h => entryV_inj h

theorem rules {w} {S : directory.Entry → Prop} {T} (h : Dir.Rules w T) (s : ∀ e, S e → T (entryV e)) : Rules w S := by
  refine ⟨fun a b x y e => entryV_inj (h.kid _ _ (s _ x) (s _ y) ?_),
    fun a b x y e n => h.gap _ _ (s _ x) (s _ y) (congrArg UScalar.val e) (entryV_inj.ne n), fun a x => h.long _ (s _ x),
    fun a b c t x y z e e' u v v' => ?_,
    fun a b x y e l => h.tail _ _ (s _ x) (s _ y) (congrArg UScalar.val e) l⟩
  · simp [e]
  · simpa only [entryV_inj.eq_iff] using
      h.two _ _ _ t (s _ x) (s _ y) (s _ z) (congrArg UScalar.val e) (congrArg UScalar.val e') u v v'

theorem mem_entries {e} {l : List directory.Entry} : entryV e ∈ l.map entryV ↔ e ∈ l :=
  List.mem_map_of_injective entryV_inj

theorem newest {l n e} (h : Dir.Newest (List.map entryV l) n (entryV e)) : Newest l n e :=
  ⟨mem_entries.1 h.1, h.2.1, fun _ m t v ne => h.2.2 _ (mem_entries.2 m) (congrArg UScalar.val t) v (entryV_inj.ne ne)⟩

/-- The entries that the mirror serves keep the rules. -/
theorem few_keys : FewKeys := fun _ _ H =>
  rules (Dir.served_rules (hist H)) fun _ ⟨_, m, e⟩ => ⟨_, List.mem_map_of_mem m, List.mem_map_of_mem e⟩

theorem waiting (c k n e) (h : directory.current c k n = ok (some e)) : e.kind = k ∧ Newest c.listed.keys.val n.val e :=
  let ⟨t, q⟩ := Dir.current_newest (of_ok (current_spec ..) h).symm
  ⟨UScalar.eq_of_val_eq t, newest q⟩

theorem same_uri {w h} (H : History w h) {m m'} (i : m ∈ h) (i' : m' ∈ h) : m.served.uri = m'.served.uri :=
  let ⟨_, u⟩ := (hist H).uri
  vec_eq (bytesV_inj.1 ((u _ (List.mem_map_of_mem i)).trans (u _ (List.mem_map_of_mem i')).symm))

theorem current_of {c k n e} (h : Dir.current (consistentV c) (UScalar.val k) (UScalar.val n) = some (entryV e)) :
    directory.current c k n = ok (some e) := by
  obtain ⟨x, p, v⟩ := WP.spec_imp_exists (current_spec c k n)
  rw [p, Option.map_injective entryV_inj (v.trans h : _ = (some e).map entryV)]

theorem mirror_rules : MirrorRules := fun m d now w m' h => by
  have h := gives_of (next_spec ..) h
  obtain ⟨a, t, s, -, l, -⟩ := Dir.next_some h
  obtain ⟨r1, r2, r3, r4⟩ := Dir.next_rules h
  refine ⟨l, dirV_inj a, UScalar.eq_of_val_eq t, vec_eq (bytesV_inj.1 (Dir.next_uri h)), fun e => ?_, fun e he n ⟨x, hx, k⟩ v => ?_, fun x hx => ?_,
    fun x hx e he k => r3 _ (mem_entries.2 hx) _ (mem_entries.2 he) (congrArg UScalar.val k),
    fun x hx b => by_contra fun n => absurd (r4 _ (mem_entries.2 hx) (mt mem_entries.1 n)) (Nat.not_le.2 b),
    fun e he => ⟨fun n => Dir.next_fresh h _ (mem_entries.2 he) (mt mem_entries.1 n), Dir.next_near h _ (mem_entries.2 he)⟩⟩
  · simp only [← mem_entries]; exact (iff_of_eq (congrArg (entryV e ∈ ·) s)).trans Dir.mem_union
  · exact r1 _ (mem_entries.2 he) (mt mem_entries.1 n) (List.any_eq_true.2 ⟨_, mem_entries.2 hx, by simp [k]⟩) v
  · simp only [← mem_entries] at hx ⊢; exact r2 _ hx

theorem selection : Selection := fun c k n => by
  obtain ⟨r, q, v⟩ := WP.spec_imp_exists (current_spec c k n)
  refine ⟨r, q, fun e h => waiting c k n e (h ▸ q), fun w e s t N => ?_⟩
  rcases r with _ | x
  · obtain ⟨-, -, -, o⟩ := Dir.shipped_some (gives_of (shipped_spec ..) s)
    obtain ⟨z, m, zk, a, b⟩ := Dir.current_none (c := consistentV c) (k := k.val) (n := n.val) (y := entryV e) o v.symm
      (Dir.mem_valid.2 ⟨mem_entries.2 N.1, congrArg UScalar.val t, N.2.1⟩)
    obtain ⟨x, j, rfl⟩ := List.mem_map.1 m
    have := N.2.2 x j (UScalar.eq_of_val_eq (zk.trans (congrArg UScalar.val t).symm)) b (by rintro rfl; exact lt_irrefl _ a)
    exact absurd a (by simp only [entryV]; omega)
  · obtain ⟨t', X⟩ := waiting c k n x q
    by_contra ne
    have ne : x ≠ e := fun z => ne (z ▸ rfl)
    have := N.2.2 x X.1 (t'.trans t.symm) X.2.1.1 ne
    have := X.2.2 e N.1 (t.trans t'.symm) N.2.1.1 ne.symm
    omega

/-! ### The bound on clocks and caches is needed -/

theorem gives_some {α β : Type} {v : α → β} {x m y} (h : x ⦃ r => Gives v r m ⦄) (e : m = some y) :
    ∃ a, x = ok (.Ok a) ∧ v a = y := by
  obtain ⟨r, rfl, g⟩ := WP.spec_imp_exists h
  rcases r with a | _
  · exact ⟨a, rfl, Option.some.inj ((show m = _ from g).symm.trans e)⟩
  · simp [e] at g

theorem no_refusal : NoRefusal := fun _ _ m w' H i l => by
  obtain ⟨c, e, q⟩ := gives_some (shipped_spec m.served w') ((hist H).accepts (List.mem_map_of_mem i) (show w'.val ≤ _ from l))
  rw [e, consistentV_inj (a₂ := ⟨m.served⟩) q]

private def rA : directory.Entry :=
  ⟨0x5303#u16, .from (3#u8 :: List.replicate num(digestBytes) 1#u8) (by simp; scalar_tac), 8640000#u64, 12960000#u64⟩
private def rB : directory.Entry :=
  ⟨0x5303#u16, .from (3#u8 :: List.replicate num(digestBytes) 2#u8) (by simp; scalar_tac), 10368000#u64, 19008000#u64⟩
private def dA : directory.Directory := ⟨.new _, .from [rA] (by simp; scalar_tac)⟩
private def dB : directory.Directory := ⟨.new _, .from [rB, rA] (by simp; scalar_tac)⟩
private theorem vA : entryV rA = Dir.keyA := by simp only [entryV, rA, alloc.vec.Vec.from_val]; decide +kernel
private theorem vB : entryV rB = Dir.keyB := by simp only [entryV, rB, alloc.vec.Vec.from_val]; decide +kernel
private theorem wA : dirV dA = ⟨[], [Dir.keyA]⟩ := by simp [dirV, dA, vA]
private theorem wB : dirV dB = ⟨[], [Dir.keyB, Dir.keyA]⟩ := by simp [dirV, dB, vA, vB]

private theorem selects (d : directory.Directory) {y} (h : Dir.current ⟨dirV d, 0⟩ 0x5303 10368000 = some y) :
    ∃ e, directory.current ⟨d⟩ 0x5303#u16 10368000#u64 = ok (some e) ∧ entryV e = y := by
  obtain ⟨o, eo, vo⟩ := WP.spec_imp_exists (current_spec ⟨d⟩ 0x5303#u16 10368000#u64)
  obtain ⟨e, rfl, ve⟩ := Option.map_eq_some_iff.1 (vo.trans h)
  exact ⟨e, eo, ve⟩

/-- If lead and age add up to more than a day, two clients can select different keys at the same reading. -/
theorem not_one_key {s g} (hs : 86400 < s + g) : ¬ OneKey s g := fun h => by
  obtain ⟨m, f, vm⟩ := gives_some (first_spec dA 9504000#u64 604800#u64)
    (y := ⟨⟨[], [Dir.keyA]⟩, 9504000, [Dir.keyA], []⟩) (by rw [wA]; decide +kernel)
  obtain ⟨m', n, vm'⟩ := gives_some (next_spec m dB 9676800#u64 604800#u64)
    (y := ⟨⟨[], [Dir.keyB, Dir.keyA]⟩, 9676800, [Dir.keyA, Dir.keyB], []⟩) (by rw [wB, vm]; decide +kernel)
  have e : m.served = dA := dirV_inj ((congrArg Dir.Mirror.served vm).trans wA.symm)
  have e' : m'.served = dB := dirV_inj ((congrArg Dir.Mirror.served vm').trans wB.symm)
  have t' : m'.at.val = 9676800 := congrArg Dir.Mirror.time vm'
  obtain ⟨x, u, vx⟩ := selects dA (y := Dir.keyA) (by rw [wA]; decide +kernel)
  obtain ⟨x', u', vx'⟩ := selects dB (y := Dir.keyB) (by rw [wB]; decide +kernel)
  have C : Fresh s g [m', m] dA 9763201 := ⟨9676800 + g, [m'], m, [], by omega, rfl, e, by simp [t']⟩
  have C' : Fresh s g [m', m] dB 10368000 := ⟨10368000, [], m', [m], by simp, rfl, e', by simp⟩
  rcases h _ _ ⟨dA⟩ ⟨dB⟩ _ _ _ _ _ _ _ (.next (.first f) n) C C' (by simp) (by simp) le_rfl u u' with rfl | q
  · exact absurd (vx.symm.trans vx') (by decide +kernel)
  · omega

theorem two_read : ∃ h d d' n e, (updated 604800#u64 0x5303#u16 0 0 86400).Reached h ∧ d ≠ d' ∧
    (∀ x ∈ [d, d'], (updated 604800#u64 0x5303#u16 0 0 86400).Read h x n.val ∧ picks x 0x5303#u16 n = .ok (some e)) := by
  obtain ⟨m, f, vm⟩ := gives_some (first_spec dA 9504000#u64 604800#u64)
    (y := ⟨⟨[], [Dir.keyA]⟩, 9504000, [Dir.keyA], []⟩) (by rw [wA]; decide +kernel)
  obtain ⟨m', n, vm'⟩ := gives_some (next_spec m dB 9676800#u64 604800#u64)
    (y := ⟨⟨[], [Dir.keyB, Dir.keyA]⟩, 9676800, [Dir.keyA, Dir.keyB], []⟩) (by rw [wB, vm]; decide +kernel)
  have e : m.served = dA := dirV_inj ((congrArg Dir.Mirror.served vm).trans wA.symm)
  have e' : m'.served = dB := dirV_inj ((congrArg Dir.Mirror.served vm').trans wB.symm)
  have t : m.at.val = 9504000 := congrArg Dir.Mirror.time vm
  have t' : m'.at.val = 9676800 := congrArg Dir.Mirror.time vm'
  have p : publish 604800#u64 0x5303#u16 dA 9504000#u64 [] = [m] := by
    have : ¬ ∀ x ∈ dA.keys.val, x.kind ≠ 0x5303#u16 := fun z => z rA (by simp [dA]) rfl
    simp only [publish, List.head?_nil, Option.elim, f, this, and_false, if_false]
    simp [val]
  have p' : publish 604800#u64 0x5303#u16 dB 9676800#u64 [m] = [m', m] := by simp [publish, n, val]
  have r : (updated 604800#u64 0x5303#u16 0 0 86400).Reached (9676800, [m', m]) := by
    have := Lists.Reached.next (L := updated 604800#u64 0x5303#u16 0 0 86400) (some dB) 9676800 (.next (some dA) 9504000 .init)
    rw [← p', ← p]; exact this
  refine ⟨_, dA, dB, 9676800#u64, rA, r, fun q => absurd (wA.symm.trans (q ▸ wB)) (by decide +kernel), ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨⟨9676800, [m'], m, [], le_rfl, le_rfl, le_rfl, rfl, e, by omega, by simp [t']⟩,
      current_of (by rw [vA]; simp only [consistentV, wA]; decide +kernel)⟩,
    ⟨9676800, [], m', [m], le_rfl, le_rfl, le_rfl, rfl, e', by omega, by simp⟩,
      current_of (by rw [vA]; simp only [consistentV, wB]; decide +kernel)⟩

end Sylvanite.Impl.Tok
