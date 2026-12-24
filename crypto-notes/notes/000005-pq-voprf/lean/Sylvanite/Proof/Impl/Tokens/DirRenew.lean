import Sylvanite.Proof.Impl.Tokens.DirLists
/-! directory.rs and mirror.rs compute the functions of Proof/Math/Tokens/DirModel: renewal, selection and the mirror. -/
open Aeneas Aeneas.Std Result ControlFlow sylvanite_tokens
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok

attribute [local simp] Dir.maxAge Dir.maxKeys Dir.maxSeen Dir.top

/-- The value, or `none` for the error Directory. -/
def Gives {α β : Type} (v : α → β) (r : core.result.Result α error.TokenError) (m : Option β) : Prop :=
  match r with
  | .Ok a => m = some (v a)
  | .Err e => e = .Directory ∧ m = none

@[simp] theorem gives_ok {α β : Type} (v : α → β) (a m) : Gives v (.Ok a) m ↔ m = some (v a) := Iff.rfl
@[simp] theorem gives_err {α β : Type} (v : α → β) (e m) : Gives v (.Err e) m ↔ e = .Directory ∧ m = none := Iff.rfl
@[simp] theorem dirV_keys (d) : (dirV d).keys = d.keys.val.map entryV := id rfl
@[simp] theorem dirV_uri (d) : (dirV d).uri = bytesV d.uri.val := id rfl

@[step] theorem shipped_spec (d : directory.Directory) (w : U64) :
    directory.shipped d w ⦃ r => Gives consistentV r (Dir.shipped (dirV d) w.val) ⦄ := by
  unfold directory.shipped Dir.shipped Dir.accept
  step* <;> simp_all [maxKeys_val, consistentV]

@[step] theorem valid_spec (c : directory.Consistent) (k : U16) (now : U64) :
    directory.valid c k now ⦃ r => r.val.map entryV = Dir.valid (consistentV c) k.val now.val ⦄ := by
  apply WP.spec_mono (filter_loop c.listed.keys.deref (directory.in_use · k now) _ entry_clone entryV
    (fun e => e.kind = k.val && decide (e.ValidAt now.val)) (fun x => by step; simp_all) (alloc.vec.Vec.new _) (by simp))
  intro r h
  rw [deref_list] at h
  exact h.trans (by simp [Dir.valid, consistentV])

@[step] theorem current_spec (c : directory.Consistent) (k : U16) (now : U64) :
    directory.current c k now ⦃ r => r.map entryV = Dir.current (consistentV c) k.val now.val ⦄ := by
  unfold directory.current Dir.current
  step as ⟨keys, hk⟩
  rw [← hk]
  split
  · have : keys.val = [] := List.length_eq_zero_iff.1 (by scalar_tac)
    simp [this]
  step as ⟨e, he⟩
  have : (keys.val.map entryV).head? = some (entryV e) := by simp [he, List.head?_eq_getElem?]; grind
  simp only [this, Option.filter_some, entry_clone, bind_tc_ok]
  step as ⟨b, hb⟩
  have hb : b = Dir.newer (consistentV c).listed.keys (entryV e) now.val := by simpa [consistentV] using hb
  rw [← hb]
  split <;> simp_all

/-! ### The mirror -/

@[step] theorem first_spec (d : directory.Directory) (now w : U64) :
    mirror.first d now w ⦃ r => Gives mirrorV r (Dir.first (dirV d) now.val w.val) ⦄ := by
  unfold mirror.first Dir.first
  simp only [entries_clone, bind_tc_ok]
  step* <;> simp_all [maxKeys_val, mirrorV]

@[step] theorem merged_spec (l keys : Slice directory.Entry) (h : l.length + keys.length ≤ Usize.max) :
    mirror.merged l keys ⦃ r => r.val.map entryV = Dir.union (l.val.map entryV) (keys.val.map entryV) ⦄ := by
  unfold mirror.merged Dir.union
  step with slice_to_vec directory.Entry.Insts.CoreCloneClone entry_clone as ⟨o, ho⟩
  rw [← ho]
  exact filter_loop keys (mirror.absent · l) _ entry_clone entryV _ (fun x => by
    unfold mirror.absent
    step* <;> simp_all [-List.mem_map]) o (by simpa [ho] using h)

@[step] theorem behind_spec (keys dropped : Slice directory.Entry) :
    mirror.behind keys dropped ⦃ r => r = Dir.behind (keys.val.map entryV) (dropped.val.map entryV) ⦄ :=
  any_loop dropped (mirror.older keys) entryV _ fun x =>
    any_loop keys (mirror.is_older · x) entryV _ fun y => by
      unfold mirror.is_older
      step* <;> simp_all [UScalar.eq_equiv]

@[step] theorem in_range_spec (m : mirror.Mirror) (d : directory.Directory) (now w : U64) :
    mirror.in_range m d now w ⦃ r => r = true ↔ m.at.val ≤ now.val ∧ now.val + w.val + 86400 ≤ 2 ^ 64 - 1 ∧
      d.keys.val.length ≤ 1024 ∧ m.served.keys.val.length ≤ 1024 ∧ m.seen.val.length ≤ 4096 ∧
      m.dropped.val.length ≤ 4096 ⦄ := by
  unfold mirror.in_range
  have h1 := maxAge_val
  have h2 := maxKeys_val
  have h3 := maxSeen_val
  have h4 : core.num.U64.MAX.val = 2 ^ 64 - 1 := rfl
  step* <;> simp only [Bool.false_eq_true, false_iff, decide_eq_true_eq] <;> scalar_tac

@[step] theorem withdraws_spec (m : mirror.Mirror) (d : directory.Directory) (now : U64) :
    mirror.withdraws m d now ⦃ r =>
      r = true ↔ Dir.gone (m.served.keys.val.map entryV) (d.keys.val.map entryV) now.val ≠ [] ⦄ := by
  unfold mirror.withdraws
  step as ⟨v, hv⟩
  simp only [deref_list] at hv
  rw [← hv]
  simp only [WP.spec_ok, ne_eq, List.map_eq_nil_iff, ← List.length_eq_zero_iff]
  scalar_tac

@[step] theorem spent_keys_spec (keys seen : Slice directory.Entry) (now : U64) :
    mirror.spent keys seen now ⦃ r => r = Dir.spent (keys.val.map entryV) (seen.val.map entryV) now.val ⦄ :=
  any_loop keys (mirror.is_spent · seen now) entryV _ fun x => by
    unfold mirror.is_spent mirror.absent
    step* <;> simp_all [-List.mem_map]

@[step] theorem next_spec (m : mirror.Mirror) (d : directory.Directory) (now w : U64) :
    mirror.next m d now w ⦃ r => Gives mirrorV r (Dir.next (mirrorV m) (dirV d) now.val w.val) ⦄ := by
  generalize hm : Dir.next (mirrorV m) (dirV d) now.val w.val = x
  simp only [Dir.next, mirrorV, dirV_keys, List.length_map, Dir.maxAge, Dir.maxKeys, Dir.maxSeen, Dir.top] at hm
  unfold mirror.next
  have h1 := maxAge_val
  have h3 := maxSeen_val
  step as ⟨b, hb⟩
  split
  swap
  · exact (WP.spec_ok _).2 ⟨rfl, hm.symm.trans (if_neg (by tauto))⟩
  have c := hb.1 ‹_›
  step as ⟨t, ht⟩
  step as ⟨edge, he0⟩
  have he : now.val + w.val + 86400 = edge.val := by scalar_tac
  step as ⟨u, hu⟩
  simp only [deref_list] at hu
  split
  swap
  · have : ¬ bytesV m.served.uri.val = bytesV d.uri.val := by simpa [hu, bytesV_inj] using ‹¬ u = true›
    exact (WP.spec_ok _).2 ⟨rfl, hm.symm.trans (if_neg (by simp only [dirV_uri]; tauto))⟩
  have hu' : bytesV m.served.uri.val = bytesV d.uri.val := by simpa [hu, bytesV_inj] using ‹u = true›
  simp only [dirV_uri, hu', and_true] at hm
  clear hu
  step as ⟨sp, hp⟩
  simp only [deref_list] at hp
  rw [← hp] at hm
  split
  · exact (WP.spec_ok _).2 ⟨rfl, hm.symm.trans (if_neg (by simp only [‹sp = true›]; tauto))⟩
  simp only [Bool.eq_false_iff.2 ‹¬ sp = true›, and_true] at hm
  clear hp
  step as ⟨wd, hw⟩
  split
  · exact (WP.spec_ok _).2 ⟨rfl, hm.symm.trans (if_neg (by tauto))⟩
  have hw := not_not.1 (mt hw.2 ‹_›)
  simp only [hw, and_true] at hm
  clear hw
  have : m.seen.deref.length + d.keys.deref.length ≤ Usize.max := by simp; scalar_tac
  step as ⟨seen, hs⟩
  step as ⟨g, hg⟩
  have : m.dropped.deref.length + g.deref.length ≤ Usize.max := by
    have := congrArg List.length hg
    simp only [List.length_map, Dir.gone] at this
    have : g.val.length ≤ 1024 := this ▸ (List.length_filter_le _ _).trans (by simp; scalar_tac)
    simp; scalar_tac
  step as ⟨dr, hd⟩
  have z : (0#u64).val = 0 := rfl
  simp only [deref_list, z] at hs hg hd
  rw [he] at c
  rw [he, ← hs, ← hg, ← hd, List.length_map, List.length_map] at hm
  clear hs hd hg hb he he0 ht
  subst hm
  split
  · split
    · step
      split <;> step* <;> simp_all [mirrorV]
    · simp_all
  · simp_all

end Sylvanite.Impl.Tok
