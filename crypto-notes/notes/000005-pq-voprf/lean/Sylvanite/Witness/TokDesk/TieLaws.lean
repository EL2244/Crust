import Sylvanite.Witness.TokDesk.TieToy
import Sylvanite.Proof.Impl.Tokens.DeskFeedsWit
/-! The setting of the family meets the hypotheses of the theorems. -/
open Aeneas Aeneas.Std Result sylvanite_tokens
namespace Sylvanite.Tok.Desk.Weak
open Final hiding Bytes
open Final.Model Final.Scheme Impl Impl.Tok Impl.Tok.Cl Impl.Tok.Cl.Wit Tok.Ind Keys

private theorem may {α} {H} {a b : α} (h : Final.May H (pure a : Toy α) b) : b = a := (PMF.mem_support_pure_iff ..).1 h
private theorem gives {α} {H} {a b : α} (h : Final.Gives H (pure a : Toy α) b) : b = a :=
  may (H := H) (by rw [Final.May, h]; simp)

private theorem val_ok {pk : Bytes} {r l ck} (h : (l, some ck) = ((), if (∀ x ∈ some r, pk = x) ∧ num(digestBytes) ≤ pk.length then some pk else none)) :
    ck = r ∧ pk = r ∧ num(digestBytes) ≤ pk.length := by
  split at h <;> rename_i c <;> cases h
  exact ⟨c.1 r rfl, c.1 r rfl, c.2⟩
private theorem sto_ok {sh r : Bytes} {l ck} (h : (l, some ck) = ((), if sh = r then some r else none)) : sh = r := by
  split at h <;> [assumption; cases h]

theorem toy_keeps (H) : Keeps toyX toyMac toyShort H where
  fine := {
    sim := ⟨fun _ _ _ _ => ⟨_, rfl⟩, fun _ _ _ _ _ _ a _ _ _ _ b => by
        cases may a; have := may b; split at this <;> cases this; simp,
      fun _ _ _ _ a _ _ _ b => by cases may a; cases may b; simp⟩
    names := ⟨fun _ _ _ _ => ⟨_, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩
    ref := fun _ _ _ _ a => (val_ok (may a)).1
    mac := fun _ _ => ⟨_, rfl⟩
    short := fun _ => ⟨_, rfl⟩ }
  validate _ _ := ⟨_, rfl⟩
  stored _ _ := ⟨_, rfl⟩
  long _ _ _ _ a := (val_ok (gives a)).2.2
  tag _ _ _ a := by cases gives a; simp
  again _ r _ _ _ a b := by
    cases gives b; obtain ⟨-, rfl, -⟩ := val_ok (gives a)
    exact ⟨(), _, by simp only [Final.Gives, if_true]; rfl, rfl⟩
  binds _ _ _ _ _ _ _ a b := by rw [← (val_ok (gives a)).2.1, ← (val_ok (gives b)).2.1]
  bindsShort _ _ _ _ _ _ _ a b _ _ := by rw [← sto_ok (gives a), ← sto_ok (gives b)]

def entry (b : U8) (x y : U64) : directory.Entry := ⟨0x5303#u16, vec (3#u8 :: List.replicate num(digestBytes) b) (by simp), x, y⟩

def dir : directory.Directory := ⟨vec [], vec [entry 4#u8 820800#u64 4000000#u64, entry 3#u8 0#u64 1814400#u64] (by simp)⟩
theorem dir_view : dirV dir = listed := by decide +kernel
theorem listed_wf : listed.WF := ⟨nofun, by decide, by
  rintro _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩) <;> exact ⟨⟨_, rfl, by decide⟩, by decide, by decide, by decide⟩⟩

theorem older_wf : older.WF := ⟨nofun, by decide, fun e h => listed_wf.2.2 e (List.mem_of_mem_tail h)⟩

/-- A list that can be read at time `n`, in either version, selects the same key as `dir` up to that time. -/
theorem as_dir {d n} (r : lists.Read () d n) : d.uri = dir.uri ∧ (∀ e ∈ d.keys.val, entryV e ∈ listed.keys) ∧
    ∀ a : U64, a.val ≤ n → Keys.picks d (typ K) a = Keys.picks dir (typ K) a := by
  rcases r with r | ⟨r, l⟩
  · obtain rfl := dirV_inj (r.trans dir_view.symm)
    exact ⟨rfl, fun e h => dir_view ▸ List.mem_map_of_mem h, fun _ _ => rfl⟩
  have k : d.keys.val.map entryV = listed.keys.tail := congrArg Directory.keys r
  refine ⟨?_, fun e h => List.mem_of_mem_tail (k ▸ List.mem_map_of_mem h), fun a h => ?_⟩
  · have : bytesV d.uri.val = [] := congrArg Directory.uri r
    exact alloc.vec.Vec.ext _ _ ((List.map_eq_nil_iff.1 this).trans rfl)
  obtain ⟨x, p, v⟩ := WP.spec_imp_exists (current_spec ⟨d⟩ (typ K) a)
  obtain ⟨y, p', v'⟩ := WP.spec_imp_exists (current_spec ⟨dir⟩ (typ K) a)
  rw [Keys.picks, Keys.picks, p, p', Option.map_injective entryV_inj (v.trans (Eq.trans ?_ v'.symm))]
  have : ¬ 820800 ≤ a.val := by omega
  simp [consistentV, r, dir_view, Dir.current, Dir.valid, Dir.newer, older, listed, Entry.ValidAt, List.filter_cons, this]

theorem consistent : Consistent feed 600 day K fine 604800 0 := by
  have c := common_one (k := typ K) (Desk.Wit.lawful (d := dir) (by rw [dir_view]; decide +kernel))
  have a : (fun (x : directory.Directory) (_ : ℕ) => some dir = some x) = fun x _ => dirV x = listed := by
    funext x _; rw [← dir_view, dirV_inj.eq_iff, Option.some.injEq]; exact propext eq_comm
  have b : (fun e => ∃ x ∈ some dir, e ∈ x.keys.val) = fun e => entryV e ∈ listed.keys := by
    funext e; simp [← dir_view, dirV, List.mem_map_of_injective entryV_inj]
  rw [a, b] at c
  have z := dir_view
  replace c : Keys.Common 604800 0 (typ K) (lists.Read ()) (lists.S ()) := ⟨c.rules, fun _ _ r => (as_dir r).2.1,
    fun _ _ _ _ r r' => (as_dir r).1.trans (as_dir r').1.symm,
    fun _ _ n n' r r' h => (as_dir r).2.2 n le_rfl ▸ (as_dir r').2.2 n' le_rfl ▸ c.alike dir dir n n' z z h,
    fun _ n e r p => (c.span dir n e z ((as_dir r).2.2 n le_rfl ▸ p)).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, fun _ n' r' =>
      (as_dir r').2.2 n' le_rfl ▸ h.2.2.2 dir n' z⟩,
    fun _ n _ n' a a' e r r' h h' p => (as_dir r').2.2 a' h' ▸ c.back dir n dir n' a a' e z z h h' ((as_dir r).2.2 a h ▸ p), c.lag⟩
  refine ⟨fun _ _ => ⟨c, fun _ _ => ⟨fun _ _ => id, fun _ => id⟩⟩, fun _ _ _ _ _ d x δ rest f g r y => ?_,
    Nat.zero_le _, le_rfl, fun _ h => h.1⟩
  have v := (of_ok (read_directory_spec rest) r).1
  have e : bytesV rest.val = (vV x).drop 8 := by rw [(of_ok (get64_spec _) g).2.1]; simp [bytesV, alloc.vec.Vec.deref]
  rcases f with f | f
  · rw [e, f, readDirectory_json listed_wf (by rw [← listing_eq]; decide +kernel)] at v
    exact .inl (Option.some.inj v)
  · rw [e, f, List.drop_left' (by simp), readDirectory_json older_wf (by decide +kernel)] at v
    refine .inr ⟨Option.some.inj v, ?_⟩
    have u : be 8 δ.val ++ bytesV rest.val = be 8 0 ++ older.json :=
      (of_ok (get64_spec _) g).2.2.symm.trans (by simpa [alloc.vec.Vec.deref] using f)
    have := congrArg beVal (List.append_inj_left u (by simp))
    rw [beVal_be _ _ (by scalar_tac), beVal_be _ _ (by decide)] at this
    omega

end Sylvanite.Tok.Desk.Weak
