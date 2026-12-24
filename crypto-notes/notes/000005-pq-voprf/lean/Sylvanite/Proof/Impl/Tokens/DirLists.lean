import Sylvanite.Gen.Tokens.Mirror
import Sylvanite.Proof.Impl.Tokens.Sha256
import Sylvanite.Proof.Impl.Tokens.View
import Sylvanite.Proof.Impl.Tokens.Loops
import Sylvanite.Proof.Math.Tokens.DirRules
/-! directory.rs computes the functions of Proof/Math/Tokens/DirModel: the tests on lists of entries. -/
open Aeneas Aeneas.Std Result ControlFlow sylvanite_tokens
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok

theorem entry_clone (e : directory.Entry) : directory.Entry.Insts.CoreCloneClone.clone e = ok e := by
  simp [directory.Entry.Insts.CoreCloneClone.clone, vec_clone core.clone.CloneU8 fun _ => rfl, lift]
theorem entries_clone (v : alloc.vec.Vec directory.Entry) :
    alloc.vec.CloneVec.clone directory.Entry.Insts.CoreCloneClone v = ok v := vec_clone _ entry_clone v
@[simp] theorem entryV_kind (e) : (entryV e).kind = e.kind.val := id rfl
@[simp] theorem entryV_key (e) : (entryV e).key = bytesV e.key.val := id rfl
@[simp] theorem entryV_nb (e) : (entryV e).nb = e.not_before.val := id rfl
@[simp] theorem entryV_na (e) : (entryV e).na = e.not_after.val := id rfl

@[simp] theorem deref_list {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

@[step] theorem same_entry_spec (a b : directory.Entry) : directory.same_entry a b ⦃ r => r = decide (entryV a = entryV b) ⦄ := by
  unfold directory.same_entry
  simp only [entryV, Entry.mk.injEq]
  step* <;> simp_all [alloc.vec.Vec.deref, UScalar.eq_equiv]

@[step] theorem valid_at_spec (e : directory.Entry) (t : U64) :
    directory.valid_at e t ⦃ r => r = decide ((entryV e).ValidAt t.val) ⦄ := by
  unfold directory.valid_at Entry.ValidAt
  step* <;> simp_all

private theorem k_len (v a b c d e) : kind.k v a b c d e ⦃ r => r.key_len = a ⦄ := by
  unfold kind.k
  simp only [lift, bind_tc_ok]
  split <;> simp

theorem key_len_spec (v : U16) : kind.kind v ⦃ r => r.map (·.key_len.val) = (kind v.val).map (·.keyLen) ⦄ := by
  unfold kind.kind sylvanite_core.params.REF_LEN
  split
  iterate 3
    step with k_len as ⟨x, hx⟩
    simp only [Option.map_some, hx]; rfl
  rename_i h1 h2 h3
  have ne : ∀ x : U16, (v = x → False) → ¬ x.val = v.val := fun x h e => h (UScalar.eq_of_val_eq e.symm)
  have : kind v.val = none := by
    simp only [kind, kinds, List.find?_eq_none, List.forall_mem_cons, decide_eq_true_eq]
    exact ⟨ne _ h1, ne _ h2, ne _ h3, by simp⟩
  simp [this]

@[step] theorem entry_ok_spec (e : directory.Entry) : directory.entry_ok e ⦃ r => r = true ↔ (entryV e).WF ⦄ := by
  rw [← Dir.entryOk_iff (by simp; scalar_tac)]
  unfold directory.entry_ok Dir.entryOk
  step with key_len_spec as ⟨o, ho⟩
  rw [entryV_kind]
  rcases hk : kind e.kind.val with _ | k <;> rcases o with _ | k' <;> simp only [hk] at ho <;> try cases ho
  · simp
  have pos : 0 < k.keyLen := (by decide : ∀ x ∈ kinds, 0 < x.keyLen) k (List.mem_of_find?_eq_some hk)
  have hl : k'.key_len.val = k.keyLen := Option.some.inj ho
  dsimp only
  split
  swap
  · have : e.key.val.length ≠ k.keyLen := by scalar_tac
    simp [this]
  have len : e.key.val.length = k.keyLen := by scalar_tac
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step as ⟨z, hz⟩
  have hd : (bytesV e.key.val).head? = some x.bv := by simp [bytesV, hx, List.head?_eq_getElem?]; grind
  have : y = z ↔ x.bv = BitVec.ofNat 8 (e.kind.val % 16) := by
    rw [UScalar.eq_equiv, hz, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ 8) (by omega)]
    simp [hy]
  split <;> simp_all

@[step] theorem key_id_spec (e : directory.Entry) (h : e.key.length + 72 ≤ Usize.max) :
    directory.key_id e ⦃ r => bytesV r.val = sha256 (entryV e).key ⦄ := by
  unfold directory.key_id
  simpa using sha256_spec e.key.deref (by simpa using h)

@[step] theorem key_path_spec (e : directory.Entry) (h : e.key.length ≤ 128) :
    directory.key_path e ⦃ r => bytesV r.val = Dir.keyPath hex (entryV e) ⦄ := by
  unfold directory.key_path Dir.keyPath
  step as ⟨s, hs⟩
  have : 2 * e.key.deref.length ≤ Usize.max := by simp; scalar_tac
  step as ⟨v, hv⟩
  have : v.val.length ≤ 256 := by
    rw [← bytesV_len, hv, hex, List.length_flatMap]; simp; scalar_tac
  have hs : bytesV s.val = ascii "/.well-known/sylvanite/" := by subst hs; simp [Array.make]; decide
  have : s.length = 23 := (bytesV_len _).symm.trans (congrArg List.length hs)
  have : s.length + v.deref.length ≤ Usize.max := by simp; scalar_tac
  step as ⟨r, hr⟩
  simp [hr, hs, hv]

@[step] theorem contains_spec (keys : Slice directory.Entry) (e : directory.Entry) :
    directory.contains keys e ⦃ r => r = decide (entryV e ∈ keys.val.map entryV) ⦄ := by
  apply WP.spec_mono (any_loop keys (directory.same_entry · e) entryV (· = entryV e) fun _ => same_entry_spec ..)
  rintro _ rfl
  rw [Bool.eq_iff_iff, List.any_eq_true]; simp [-List.mem_map]

@[step] theorem has_kind_spec (keys : Slice directory.Entry) (k : U16) :
    directory.has_kind keys k ⦃ r => r = Dir.hasKind (keys.val.map entryV) k.val ⦄ :=
  any_loop keys (directory.of_kind · k) entryV _ fun _ => by simp [directory.of_kind, UScalar.eq_equiv]

@[step] theorem clash_spec (a b : directory.Entry) (gap : U64) :
    directory.clash a b gap ⦃ r => r = Dir.clash gap.val (entryV a) (entryV b) ⦄ := by
  unfold directory.clash Dir.clash
  split <;> step* <;> rw [Bool.eq_iff_iff] <;> simp_all [UScalar.eq_equiv] <;> omega

@[step] theorem clash_one_spec (keys : Slice directory.Entry) (e : directory.Entry) (gap : U64) :
    directory.clash_one keys e gap ⦃ r => r = (keys.val.map entryV).any (Dir.clash gap.val · (entryV e)) ⦄ :=
  any_loop keys (directory.clash · e gap) entryV _ fun _ => clash_spec ..

@[step] theorem clash_any_spec (keys : Slice directory.Entry) (gap : U64) :
    directory.clash_any keys gap ⦃ r => r = !decide (Dir.Apart gap.val (keys.val.map entryV)) ⦄ := by
  apply WP.spec_mono (search_loop keys true (fun l => ¬ Dir.Apart gap.val (l.map entryV))
    (fun x => directory.clash_any_loop.body keys gap x.1 x.2) (by simp [Dir.Apart])
    (fun i => mt (List.Pairwise.sublist ((List.take_sublist i _).map _))) (fun _ => rfl) ?_ ?_)
  · intro r h; cases r <;> simp_all
  · intro i h
    have : ¬ i < keys.len := by scalar_tac
    exact if_neg this
  · intro i h n
    unfold directory.clash_any_loop.body
    step*
    refine ⟨_, _, rfl, by assumption, ?_⟩
    simp only [Dir.Apart, not_not] at n
    simp_all [Dir.Apart, List.pairwise_append, List.slice, -List.take_append_getElem, -List.map_take, -List.mem_map, -List.any_map]

@[step] theorem repeats_spec (keys : Slice directory.Entry) : directory.repeats keys ⦃ r => r = Dir.repeats (keys.val.map entryV) ⦄ :=
  clash_any_spec keys 0#u64

@[step] theorem in_use_spec (e : directory.Entry) (k : U16) (t : U64) :
    directory.in_use e k t ⦃ r => r = (decide ((entryV e).kind = k.val) && decide ((entryV e).ValidAt t.val)) ⦄ := by
  unfold directory.in_use
  step* <;> simp_all [UScalar.eq_equiv]

@[step] theorem together_spec (keys : Slice directory.Entry) (k : U16) (t : U64) :
    directory.together keys k t ⦃ r => r.val = Dir.together (keys.val.map entryV) k.val t.val ⦄ := by
  unfold directory.together directory.together_loop Dir.together
  generalize hp : (fun e : Entry => decide (e.kind = k.val) && decide (e.ValidAt t.val)) = p
  apply loop.spec_decr_nat (fun x : Usize × Usize => keys.length - x.2.val)
    (fun x => x.2.val ≤ keys.length ∧ x.1.val ≤ x.2.val ∧ x.1.val = ((keys.val.take x.2.val).map entryV).countP p)
  · rintro ⟨a, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold directory.together_loop.body
    dsimp only
    split
    · have h : i.val < keys.val.length := by scalar_tac
      step as ⟨e, he⟩
      step as ⟨b, hb⟩
      have hb : b = p (entryV e) := hp ▸ hb
      split <;> step* <;> refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩ <;>
        simp_all [List.take_succ_eq_append_getElem h, -List.map_take, -List.take_append_getElem, -List.countP_map]
    · rw [List.take_of_length_le (by scalar_tac)] at h3
      exact (WP.spec_ok _).2 h3
  · simp

@[step] theorem lingers_spec (keys : Slice directory.Entry) (e : directory.Entry) :
    directory.lingers keys e ⦃ r => r = Dir.lingers (keys.val.map entryV) (entryV e) ⦄ :=
  any_loop keys (directory.replaces · e) entryV _ fun x => by
    unfold directory.replaces
    have := sat_sub e.not_after x.not_before
    have t : directory.TAIL.val = 2592000 := by unfold directory.TAIL; rfl
    simp only [lift, bind_tc_ok]
    split <;> [split; skip] <;> simp_all [UScalar.eq_equiv]

@[step] theorem lasting_spec (keys : Slice directory.Entry) (w : U64) :
    directory.lasting keys w ⦃ r => r = Dir.lasting (keys.val.map entryV) w.val ⦄ :=
  all_loop keys (directory.lasts keys · w) entryV _ fun x => by
    unfold directory.lasts
    have := sat_sub x.not_after x.not_before
    simp only [lift, bind_tc_ok]
    step* <;> simp_all

@[step] theorem spaced_spec (keys : Slice directory.Entry) (w : U64) :
    directory.spaced keys w ⦃ r => r = Dir.spaced (keys.val.map entryV) w.val ⦄ := by
  unfold directory.spaced Dir.spaced
  split
  · have : max w.val 1 = 1 := by scalar_tac
    step* <;> simp_all
  · have : max w.val 1 = w.val := by scalar_tac
    step* <;> simp_all

@[step] theorem all_later_spec (keys : Slice directory.Entry) (e : directory.Entry) : directory.all_later keys e ⦃ r =>
    r = (keys.val.map entryV).all fun a => a.kind ≠ e.kind.val || e.not_before.val < a.nb ⦄ :=
  all_loop keys (directory.later · e) entryV _ fun x => by
    unfold directory.later
    step* <;> simp_all [UScalar.eq_equiv]

@[step] theorem ordered_spec (keys : Slice directory.Entry) :
    directory.ordered keys ⦃ r => r = decide (Dir.Ordered (keys.val.map entryV)) ⦄ := by
  apply WP.spec_mono (search_loop keys false (fun l => ¬ Dir.Ordered (l.map entryV))
    (fun x => directory.ordered_loop.body keys x.1 x.2) (by simp [Dir.Ordered])
    (fun i => mt (List.Pairwise.sublist ((List.take_sublist i _).map _))) (fun _ => rfl) ?_ ?_)
  · intro r h; cases r <;> simp_all
  · intro i h
    have : ¬ i < keys.len := by scalar_tac
    exact if_neg this
  · intro i h n
    unfold directory.ordered_loop.body
    step*
    refine ⟨_, _, rfl, by assumption, ?_⟩
    simp only [Dir.Ordered, not_not] at n
    simp_all [Dir.Ordered, List.pairwise_append, List.slice, -List.take_append_getElem, -List.map_take, -List.mem_map, -List.all_map]

attribute [local simp] Dir.horizon Dir.maxAge
theorem horizon_val : directory.HORIZON.val = 69120000 := by simp [global_simps]
theorem maxAge_val : directory.MAX_AGE.val = 86400 := by simp [global_simps]
theorem maxKeys_val : directory.MAX_KEYS.val = 1024 := by simp [global_simps]
theorem maxSeen_val : mirror.MAX_SEEN.val = 4096 := by simp [global_simps]

@[step] theorem far_spec (keys : Slice directory.Entry) (now : U64) :
    directory.far keys now ⦃ r => r = Dir.far (keys.val.map entryV) now.val ⦄ := by
  unfold directory.far Dir.far
  rw [Dir.horizon, ← horizon_val, ← sat_add]
  simp only [lift, bind_tc_ok]
  exact any_loop keys (directory.ends_after · (core.num.U64.saturating_add now directory.HORIZON)) entryV _ fun _ => by simp [directory.ends_after]

@[step] theorem early_spec (keys seen before : Slice directory.Entry) (edge now : U64) : directory.early keys seen before edge now ⦃ r =>
    r = Dir.early (keys.val.map entryV) (seen.val.map entryV) (before.val.map entryV) edge.val now.val ⦄ :=
  any_loop keys (directory.is_early · seen before edge now) entryV _ fun x => by
    unfold directory.is_early
    step
    split <;> step* <;> simp_all [-List.mem_map]

@[step] theorem gone_spec (before keys : Slice directory.Entry) (t : U64) : directory.gone before keys t ⦃ r =>
    r.val.map entryV = Dir.gone (before.val.map entryV) (keys.val.map entryV) t.val ⦄ :=
  filter_loop before (directory.is_gone · keys t) _ entry_clone entryV _ (fun x => by
    unfold directory.is_gone
    step* <;> simp_all [-List.mem_map]) (alloc.vec.Vec.new _) (by simp)

@[step] theorem newer_spec (keys : Slice directory.Entry) (e : directory.Entry) (now : U64) :
    directory.newer keys e now ⦃ r => r = Dir.newer (keys.val.map entryV) (entryV e) now.val ⦄ :=
  any_loop keys (directory.is_newer · e now) entryV _ fun x => by
    unfold directory.is_newer
    step* <;> simp_all [UScalar.eq_equiv]

end Sylvanite.Impl.Tok
