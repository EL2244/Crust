import Aggregate.Outer.Proof.Reader.ModSoundCore
import Aggregate.Outer.Proof.Scheme.Top
import Aggregate.Outer.Statement.Reader

namespace Aggregate.Reader.Mod
open Classical Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme
open Aggregate.Iop.CompileOuter (Words stmtOf)
open Aggregate.Iop.Entries (Entry)
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)

noncomputable def seen (F : Fixed Nw) (g : Cell Srt → Val) (id : Val) (o : Given Nw)
    (x : (ℕ → Entry) × (ℕ → Word) × Run Srt) : Seen Nw :=
  ⟨o, x.1, x.2.1, x.2.2, (parse F id o).log g fun _ => none⟩

def Sound (F : Fixed Nw) : Prop :=
  ∀ g id o x, (parse F id o).on g = some x → Tested F id (seen F g id o x) ∧
    (o.com.at 0).val % 256 = 0x7d ∧ x.2.2.chain.cls = o.bytes.headD 0

theorem e_eq (F : Fixed Nw) : F.e = e2 := Equiv.ext fun p => F.low2 p.1 p.2
theorem e4_eq (F : Fixed Nw) : F.e4 = e4 := Equiv.ext F.low4

theorem len_le : ∀ b : Cls, len b ≤ 524 := by
  decide +kernel

theorem len_small (b : Cls) : len b + 13 ≤ Nw := by
  have := len_le b
  unfold Nw
  omega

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
  cases hk : kindOf own (o.bytes.headD 0) with
  | none => rw [hk] at h; cases h
  | some kd =>
    rw [hk] at h
    obtain ⟨r, h', e⟩ := Calls.ends_bind.1 h
    clear h
    obtain ⟨T, rfl, e⟩ := Option.bind_eq_some_iff.1 (show r.bind _ = some x from e)
    obtain ⟨ch, hp, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [sysOf, hk] at h'
    obtain ⟨a1, a2, a3⟩ := outerCheck_sound own own_sub F.Ms len hk hu (((layout.2.2 Nw F).1 _ c3.1).1 _ _ _) rfl
      (len_small _) h' hp
    refine ⟨?_, c2.1, a1⟩
    rw [← c3.2.1] at c8 c9 a2
    unfold Tested Seen.stmt Seen.nm Seen.cls oracle reading
    dsimp only
    rw [a1, e_eq, e4_eq]
    exact ⟨⟨u, hu, c1⟩, c3, c8, rfl, a2, a3, c9⟩

end Aggregate.Reader.Mod
