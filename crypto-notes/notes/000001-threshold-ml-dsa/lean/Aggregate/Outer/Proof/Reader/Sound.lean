import Aggregate.Outer.Proof.Reader.SoundCore
import Aggregate.Outer.Statement.Bytes

namespace Aggregate.Reader
open Classical Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.KeyLists

noncomputable def seen (F : Fixed Nw) (g : Cell Srt → Val) (id : Val) (o : Given (each F))
    (x : (each F).Part × (ℕ → Word) × Run Srt) : Seen (each F) :=
  ⟨o, x.1, x.2.1, x.2.2, (parse F id o).log g fun _ => none⟩

def Sound (F : Fixed Nw) : Prop :=
  ∀ g id o x, (parse F id o).on g = some x → Tested F (each F) id (seen F g id o x) ∧
    (o.com.at 0).val % 256 = 0x77 ∧ x.2.2.chain.cls = o.bytes.headD 0

theorem e_eq (F : Fixed Nw) : F.e = e2 := Equiv.ext fun p => F.low2 p.1 p.2
theorem e4_eq (F : Fixed Nw) : F.e4 = e4 := Equiv.ext F.low4

theorem length_flat {ι : Type} (n : ℕ) (f : ι → List Word) (h : ∀ k, (f k).length = n) :
    ∀ l : List ι, (l.flatMap f).length = n * l.length
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, List.length_append, h, length_flat n f h l, List.length_cons]; ring

theorem length_stmt (F : Fixed Nw) {b : Cls} (h : (each F).table.lookup b.val ≠ none) (com : Words Nw) (nm acc) :
    (stmtFor F (each F) com b nm acc).length = (each F).len b := by
  have h1 : (accWords b ((each F).shape b) acc).length = 4 * nv b + 4 := by
    refine List.length_append.trans (congrArg₂ (· + ·) ((length_flat 4 _ (fun k => ?_) _).trans ?_) (by simp))
    · split <;> simp
    · simp [nv]
  have h2 : ∀ (s : Entries.Shape) (k : ℕ), ((each F).payload s k com nm).length = (each F).size s k := fun s k => by
    show ((List.range k).flatMap _).length = k * (s.lc - s.ln + 2 ^ s.ln / 64 + 7)
    rw [length_flat (s.lc - s.ln + 2 ^ s.ln / 64 + 7) _ fun c => ?_, List.length_range, Nat.mul_comm]
    simp only [bitWords, List.length_append, List.length_map, List.length_range, List.length_ofFn]
  simp only [stmtFor, statement, List.length_append, h1, h2, Form.len, if_neg h, saltOf]
  simp
  omega

theorem table_small : ∀ b : Cls, ∀ x ∈ ([(17, 8, 8, 1), (19, 8, 8, 1), (21, 8, 8, 4), (23, 8, 8, 4), (113, 10, 10, 1),
    (115, 10, 10, 1), (117, 10, 10, 4), (119, 10, 10, 4), (25, 14, 12, 1), (27, 14, 12, 1),
    (121, 14, 12, 4), (123, 14, 12, 4)] : List (ℕ × ℕ × ℕ × ℕ)).lookup b.val,
    36 + 4 * nv b + x.2.2 * (x.1 - x.2.1 + 2 ^ x.2.1 / 64 + 7) + 13 ≤ Nw := by
  decide +kernel

theorem len_small (F : Fixed Nw) (b : Cls) : (each F).len b + 13 ≤ Nw := by
  unfold Form.len Form.shape Form.k
  cases e : (each F).table.lookup b.val with
  | none => rw [if_pos rfl]; unfold Nw; omega
  | some x => rw [if_neg (Option.some_ne_none x)]; exact table_small b x e

theorem parse_sound (F : Fixed Nw) : Sound F := by
  intro g id o x hx
  have h := Calls.ends_log g (parse F id o) fun _ => none
  rw [hx] at h
  unfold seen
  generalize (parse F id o).log g (fun _ => none) = D at h ⊢
  obtain ⟨u, hu, h⟩ := h
  dsimp only at h
  split at h
  swap
  · cases h
  rename_i hc
  obtain ⟨c1, c2, c3, -, -, -, -, c8, c9⟩ := hc
  cases hk : kindOf (o.bytes.headD 0) with
  | none => rw [hk] at h; cases h
  | some kd =>
    rw [hk] at h
    obtain ⟨r, h', e⟩ := Calls.ends_bind.1 h
    clear h
    obtain ⟨T, rfl, e⟩ := Option.bind_eq_some_iff.1 (show r.bind _ = some x from e)
    obtain ⟨ch, hp, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [sysOf, hk] at h'
    obtain ⟨a1, a2, a3⟩ := outerCheck_sound F.Ms (each F).len hk hu (length_stmt F c3.1 _ _ _) rfl (len_small F _) h' hp
    refine ⟨?_, c2.1, a1⟩
    rw [← c3.2.1] at c8 c9 a2
    unfold Tested Seen.stmt Seen.nm Seen.cls oracle reading
    dsimp only
    rw [a1, e_eq, e4_eq]
    exact ⟨⟨u, hu, c1⟩, c3, c8, rfl, a2, a3, c9⟩

end Aggregate.Reader
