import Sylvanite.Proof.Impl.Tokens.DeskFeeds
/-! Witnesses for Spec/Tokens/DeskFeeds.lean. -/
open Aeneas Aeneas.Std Result sylvanite_tokens
namespace Sylvanite.Tok.Desk.Wit
open Impl Impl.Tok Keys
open Engine (completed)

def ent (b : U8) (x y : U64) : directory.Entry := ⟨0x5303#u16, .from (3#u8 :: List.replicate num(digestBytes) b) (by simp; scalar_tac), x, y⟩
def rA := ent 1#u8 8640000#u64 12960000#u64
def rB := ent 2#u8 10368000#u64 19008000#u64
def rC := ent 2#u8 8640000#u64 12960000#u64
def keyC : Entry := { Dir.keyA with key := Dir.keyB.key }
def dA : directory.Directory := ⟨.new _, .from [rA] (by simp; scalar_tac)⟩
def dB : directory.Directory := ⟨.new _, .from [rB, rA] (by simp; scalar_tac)⟩
def dC : directory.Directory := ⟨.new _, .from [rC] (by simp; scalar_tac)⟩
theorem vA : entryV rA = Dir.keyA := by simp only [entryV, rA, ent, alloc.vec.Vec.from_val]; decide +kernel
theorem vB : entryV rB = Dir.keyB := by simp only [entryV, rB, ent, alloc.vec.Vec.from_val]; decide +kernel
theorem vC : entryV rC = keyC := by simp only [entryV, rC, ent, alloc.vec.Vec.from_val]; decide +kernel
theorem wA : dirV dA = ⟨[], [Dir.keyA]⟩ := by simp [dirV, dA, vA]
theorem wB : dirV dB = ⟨[], [Dir.keyB, Dir.keyA]⟩ := by simp [dirV, dB, vA, vB]
theorem wC : dirV dC = ⟨[], [keyC]⟩ := by simp [dirV, dC, vC]

theorem wf {e : Entry} (h : e = Dir.keyA ∨ e = Dir.keyB ∨ e = keyC) : e.WF := by
  rcases h with rfl | rfl | rfl <;> exact ⟨⟨Tok.kinds[0], by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem sA : Short dA := by rw [Short, wA]; exact ⟨⟨nofun, by simp, by simpa using wf (.inl rfl)⟩, by decide +kernel⟩
theorem sB : Short dB := by
  rw [Short, wB]; exact ⟨⟨nofun, by simp, by simpa using ⟨wf (.inr (.inl rfl)), wf (.inl rfl)⟩⟩, by decide +kernel⟩
theorem sC : Short dC := by rw [Short, wC]; exact ⟨⟨nofun, by simp, by simpa using wf (.inr (.inr rfl))⟩, by decide +kernel⟩

theorem written {d} (s : Short d) : ∃ x, json.write_directory d = ok x ∧ json.read_directory x.deref = ok (.Ok d) :=
  let ⟨x, e, _⟩ := WP.spec_imp_exists (write_directory_spec d (by have := s.2; scalar_tac))
  ⟨x, e, read_written s e (deref_list _)⟩

theorem filed {d x} (s : Short d) (wx : json.write_directory d = ok x) (δ : U64) : ∃ z rest, lists.dated δ x.deref = ok z ∧
    bytes.get64 z.deref = ok (some (δ, rest)) ∧ json.read_directory rest = ok (.Ok d) := by
  have lx : x.deref.length ≤ 2 ^ 30 := by have := written_len s wx; simp [Slice.length]; omega
  obtain ⟨z, dz, vz⟩ := WP.spec_imp_exists (dated_spec δ x.deref lx)
  obtain ⟨o, go, vo⟩ := WP.spec_imp_exists (get64_spec z.deref)
  rcases o with _ | ⟨δ', rest⟩
  · have := congrArg List.length vz
    simp [be, Slice.length] at this vo; omega
  obtain ⟨rfl, vr⟩ := get_dated lx dz go
  exact ⟨z, rest, dz, go, read_written s wx (vr.trans (deref_list _))⟩

theorem lawful {d} (h : Dir.shipped (dirV d) 604800 = some ⟨dirV d, 0⟩) : directory.shipped d 604800#u64 = ok (.Ok ⟨d⟩) := by
  obtain ⟨c, e, q⟩ := gives_some (shipped_spec d 604800#u64) h
  rw [e, consistentV_inj (a₂ := ⟨d⟩) q]

theorem check_needed : CheckNeeded := fun δ => by
  obtain ⟨x, wx, -⟩ := written sA
  obtain ⟨x', wx', -⟩ := written sC
  obtain ⟨y, u, -, a, q⟩ := filed sA wx δ
  obtain ⟨y', u', -, a', q'⟩ := filed sC wx' δ
  have ne : rA.key ≠ rC.key := fun e => absurd (vA.symm.trans ((congrArg (fun z => entryV { rA with key := z }) e).trans vC)) (by decide +kernel)
  refine ⟨y, y', u, u', dA, dC, rA, rC, 9676800#u64, a, q, lawful (by rw [wA]; decide +kernel), a', q',
    lawful (by rw [wC]; decide +kernel), current_of (by rw [vA]; simp only [consistentV, wA]; decide +kernel),
    current_of (by rw [vC]; simp only [consistentV, wC]; decide +kernel), ne, fun Λ F D P k ok v o p r l c c' h => ?_⟩
  have C := (h.1 _ r.lists).1
  have f := h.2.1 _ r p.1 (Nat.le_add_right ..) (by omega)
  have := C.rules.gap rA rC (C.mem _ _ (f dA _ _ _ c a q l) _ (by simp [dA])) (C.mem _ _ (f dC _ _ _ c' a' q' l) _ (by simp [dC]))
    rfl fun e => ne (congrArg _ e)
  have e : rA.not_before = rC.not_before := rfl
  rw [e] at this; omega

theorem tick {w k D L t t' a a' h} (r : (published w k D L).Reached (t, a, h)) (l : t < t') (u : t' < 2 ^ 62) (m : a ≤ a')
    (e : a' = t' + L) : (published w k D L).Reached (t', a', h) := by
  subst e
  have := Feed.Reached.next (.inl t') r
  rw [Feed.pass, Sum.elim_inl, if_pos ⟨l, u⟩] at this
  change (published w k D L).Reached (t', max a (t' + L), h) at this
  rwa [max_eq_right m] at this

theorem put {w k D L t a h d} {x : Cl.V} (r : (published w k D L).Reached (t, a, h)) (rd : json.read_directory x.deref = ok (.Ok d))
    (s : Short d) (u : U64) (v : u.val = a) (e : a = t + L) : (published w k D L).Reached (t, a, publish w k d u h) := by
  subst v
  have := Feed.Reached.next (.inr (some x.deref)) r
  change (published w k D L).Reached (t, (checked w k D L).next (some x.deref) t (u.val, h)) at this
  have lt : u.val < 2 ^ 64 := by scalar_tac
  have c : ∀ y (_ : y = u.val) (q : y < 2 ^ 64), U64.ofNatCore y q = u := by rintro _ rfl q; rfl
  simp only [checked, updated, Option.bind_some, rd, show val (ok (.Ok d) : Result (core.result.Result _ error.TokenError)) = some (.Ok d) by simp [val],
    if_pos (show (Directory.json ⟨bytesV d.uri.val, d.keys.val.map entryV⟩).length + 8 ≤ 65536 from s.2), ← e, max_self, lt, dif_pos] at this
  rwa [c _ rfl] at this

theorem admitted : Admitted := by
  have ty : typ kinds[0] = 0x5303#u16 := by decide +kernel
  unfold Admitted
  have cs := (published_sound 604800#u64 3000 3600 86400 kinds[0] (fun _ => False) le_rfl nofun (by decide) (by decide)).1.2.1
  rw [ty] at cs ⊢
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
  obtain ⟨x, wx, r⟩ := written sA
  obtain ⟨x', wx', r'⟩ := written sB
  obtain ⟨z, rest, dz, go, rz⟩ := filed sA wx 9504000#u64
  obtain ⟨z', rest', dz', go', rz'⟩ := filed sB wx' 9676800#u64
  let F := published 604800#u64 0x5303#u16 3000 3600
  have R : F.Reached (9680400, 9684000, [m', m]) := by
    have h₁ : F.Reached (9500400, 9504000, []) := tick .init (by omega) (by omega) (by omega) (by omega)
    have h₂ : F.Reached (9500400, 9504000, [m]) := p ▸ put h₁ r sA 9504000#u64 rfl (by omega)
    have h₃ : F.Reached (9673200, 9676800, [m]) := tick h₂ (by omega) (by omega) (by omega) (by omega)
    have h₄ : F.Reached (9673200, 9676800, [m', m]) := p' ▸ put h₃ r' sB 9676800#u64 rfl (by omega)
    exact tick h₄ (by omega) (by omega) (by omega) (by omega)
  have fz : F.file (9684000, [m', m]) 9680400 z :=
    ⟨9504000#u64, x, [m'], m, [], by simp, rfl, by simp [UScalar.le_equiv, t], by simp [UScalar.le_equiv, t'], e ▸ wx, dz⟩
  have fz' : F.file (9684000, [m', m]) 9680400 z' :=
    ⟨9676800#u64, x', [], m', [m], by simp, rfl, by simp [UScalar.le_equiv, t'], nofun, e' ▸ wx', dz'⟩
  have tm (c : accept.Config) (a : c.period.val = 86400) (b : c.window.val = 604800) {y : Cl.V} {δ : U64} {u} (g : bytes.get64 y.deref = ok (some (δ, u)))
      (l : 9504000 ≤ δ.val ∧ δ.val ≤ 9676800) (f : F.file (9684000, [m', m]) 9680400 y) :
      F.Timely 3000 c (9680400, 9684000, [m', m]) 9680400 ⟨.Bytes y, none, none, 0, none⟩ := by
    have nv : (Visits.reading 9680400 0 0).val = 9680400 := by decide +kernel
    obtain ⟨v, p, q⟩ := dates (completed c) (Visits.reading 9680400 0 0) y (by rw [(completed_eq c).1]; omega) (by rw [(completed_eq c).1, nv, a]; decide)
    rw [(completed_eq c).1, (completed_eq c).2, nv, a, b] at q
    obtain rfl := q.2 ⟨_, _, g, by omega, by omega⟩
    exact ⟨by simp, by simp, by rw [a]; decide, by decide, y, rfl, f, p⟩
  refine ⟨_, ⟨.Bytes z, none, none, 0, none⟩, ⟨.Bytes z', none, none, 0, none⟩, Cl.vV rA.key, R,
    ⟨m, m', rfl, fun q => ?_, ⟨z, _, _, rfl, go, e ▸ rz⟩, z', _, _, rfl, go', e' ▸ rz'⟩,
    ⟨dA, 9680400, rA, 9676800#u64, cs _ R 9680400 (by simp) (by simp) dA z _ _ fz go rz (by decide), rfl, (by decide : (9676800#u64 : U64).val = 9680400 / 86400 * 86400),
      by rw [ty]; exact current_of (by rw [vA]; simp only [consistentV, wA]; decide +kernel),
      (by decide : (9680400 / 86400 + 2) * 86400 ≤ (12960000#u64 : U64).val), rfl⟩,
    fun c a b => ⟨tm c a b go (by decide) fz, tm c a b go' (by decide) fz'⟩⟩
  rw [e, e'] at q
  exact absurd (wA.symm.trans (q ▸ wB)) (by decide +kernel)

end Sylvanite.Tok.Desk.Wit
